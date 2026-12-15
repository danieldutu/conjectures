import Stretch
namespace Packing.Scan

/-- Debt records zeros added at the tail until a matching insertion
before both variable parts restores the required position sum. -/
structure Region (n l h debt : Nat) (z : Word) : Prop where
  good : z.length = n+8 ∧ wsum z + debt = n+8 ∧ 2 ≤ weight (z.take (n+1))
  lo : 2 ≤ weight (z.drop l)
  hi : weight (z.drop h) ≤ 1

structure Fit (a : Case) (φ : Word → Word) (n l h debt : Nat) : Prop where
  nd : (names φ a.rows).Nodup
  part : ∀ r ∈ a.rows, Region n l h debt (φ r.1)
  back : ∀ r ∈ a.rows, ∀ y, Opt n (φ r.1) y →
    ∃ x, Opt a.n r.1 x ∧ ∀ u ∈ delBall x, φ u ∈ delBall y

def baseCheck (a : Case) (l h : Nat) (cs : List (Nat × Nat)) :=
  decide ((names id a.rows).Nodup) &&
  a.rows.all fun r =>
    let z := r.1
    decide (z.length = a.n+8 ∧ wsum z = a.n+8 ∧ 2 ≤ weight (z.take (a.n+1)) ∧
      2 ≤ weight (z.drop l) ∧ weight (z.drop h) ≤ 1) &&
    cs.all fun ck => decide ((z.drop ck.1).take 2 = [false,false] ∧ weight (z.drop ck.1) = ck.2)

def Clear (a : Case) (φ : Word → Word) (c k : Nat) :=
  ∀ r ∈ a.rows, Ready c (φ r.1) ∧ weight ((φ r.1).drop c) = k

theorem base {a : Case} {l h : Nat} {cs : List (Nat × Nat)}
    (ok : baseCheck a l h cs = true) :
    Fit a id a.n l h 0 ∧ ∀ c k, (c,k) ∈ cs → Clear a id c k := by
  simp only [baseCheck,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at ok
  refine ⟨⟨ok.1,?_,fun _ _ y hy => ⟨y,hy,fun _ e => e⟩⟩,?_⟩
  · intro r hr
    obtain ⟨hl,hs,hw,lo,hi⟩ := (ok.2 r hr).1
    exact ⟨⟨hl,hs,hw⟩,lo,hi⟩
  exact fun c k hk r hr => (ok.2 r hr).2 (c,k) hk

theorem earlier {a : Case} {φ : Word → Word} {n l h debt c k d : Nat}
    (fit : Fit a φ n l h debt) (cl : Clear a φ c k) (lt : c+2 ≤ d) (hd : d < n) (b : Nat) :
    Clear a (pump d b ∘ φ) c k := by
  intro r hr
  have len := (fit.part r hr).good.1
  obtain ⟨ready,wt⟩ := cl r hr
  unfold Ready at *
  simp only [Function.comp_apply]
  rw [List.take_drop,takeP lt (by omega),← List.take_drop,leftWt (by omega) (by omega)]
  exact ⟨ready,wt⟩

theorem grow {a : Case} {φ : Word → Word} {n l h debt c k : Nat}
    (fit : Fit a φ n l h debt) (cl : Clear a φ c k) (hc : c < n)
    (b l' h' debt' : Nat) (mass : b*k + debt' = b + debt) (pos :
      (h ≤ c ∧ l ≤ c ∧ l' = l ∧ h' = h) ∨ (c ≤ l ∧ c ≤ h ∧ l' = l+b ∧ h' = h+b)) :
    Fit a (pump c b ∘ φ) (n+b) l' h' debt' := by
  constructor
  · have e : names (pump c b ∘ φ) a.rows = (names φ a.rows).map (pump c b) := by
      simp [names,Function.comp_def]
    rw [e]
    apply List.pairwise_map.mpr
    apply fit.nd.imp_of_mem
    intro x y hx hy ne eq
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hx
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hy
    have lp := (fit.part p hp).good.1
    have lq := (fit.part q hq).good.1
    have re := restore (w:=φ p.1) (c:=c) (a:=b) (by omega)
    rw [eq,restore (by omega)] at re
    exact ne re.symm
  · intro r hr
    obtain ⟨⟨len,sm,wt⟩,lo,hi⟩ := fit.part r hr
    simp only [Function.comp_apply]
    let w := pump c b (φ r.1)
    have g : w.length = n+b+8 ∧ wsum w + debt' = n+b+8 ∧ 2 ≤ weight (w.take (n+b+1)) := by
      unfold w
      refine ⟨by rw [pump_length]; omega,by rw [sumP,(cl r hr).2]; omega,?_⟩
      rw [show n+b+1 = n+1+b by omega,← pump_take_pump (by omega) (by omega),pump_weight]
      exact wt
    rcases pos with ⟨x,y,rfl,rfl⟩|⟨x,y,rfl,rfl⟩
    · exact ⟨g,by rw [leftWt y (by omega)]; exact lo,by rw [leftWt x (by omega)]; exact hi⟩
    · exact ⟨g,by rw [rightWt x (by omega)]; exact lo,by rw [rightWt y (by omega)]; exact hi⟩
  · intro r hr y hy
    obtain ⟨x,ox,rfl,dy⟩ := transport (a:=b) hc (cl r hr).1 hy
    obtain ⟨w,ow,dx⟩ := fit.back r hr x ox
    exact ⟨w,ow,fun u hu => dy _ (dx u hu)⟩

end Packing.Scan
