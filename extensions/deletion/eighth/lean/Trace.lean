import ScanProof
namespace Packing.Scan

abbrev Choice := Word → Option Word

def misses (f : Choice) (L : List Word) := (L.filter fun z => (f z).isNone).length
def Used (f : Choice) (L : List Word) (w : Word) :=
  ∃ z ∈ L, ∃ y, f z = some y ∧ w ∈ delBall y
def Tracks (f : Choice) (L : List Word) (φ : Word → Word) (ds : List Word) (s : State) :=
  s.1 ≤ misses f L ∧ ∀ w ∈ unpack ds s.2, Used f L (φ w)
def names (φ : Word → Word) (rs : Rows) := rs.map fun r => φ r.1
def Apart (f : Choice) := ∀ z t x y, z ≠ t → f z = some x → f t = some y →
  ∀ u ∈ delBall x, u ∉ delBall y
def Admits (n : Nat) (φ : Word → Word) (f : Choice) (z : Word) :=
  ∀ y, f (φ z) = some y → ∃ x, x.length = n ∧ 2 ≤ weight x ∧
    x ++ List.replicate 7 false ∈ delBall z ∧ ∀ u ∈ delBall x, φ u ∈ delBall y

theorem keepDup {α : Type} [BEq α] [LawfulBEq α] {a : α} {l : List α}
    (h : a ∈ l) : a ∈ l.eraseDups := by
  match l with
  | [] => contradiction
  | b::t =>
    rw [List.eraseDups_cons,List.mem_cons]
    by_cases e : a = b
    · exact Or.inl e
    exact Or.inr (keepDup (List.mem_filter.mpr ⟨(List.mem_cons.mp h).resolve_left e,by simp [e]⟩))
termination_by l.length
decreasing_by exact Nat.lt_succ_of_le (List.length_filter_le _ _)

theorem optionMem {n : Nat} {x z : Word} (hl : x.length = n) (hw : 2 ≤ weight x)
    (hx : x ++ List.replicate 7 false ∈ delBall z) (ds : List Word) :
    mask (delBall x) ds ∈ options n ds z := by
  unfold options
  apply keepDup
  apply List.mem_filterMap.mpr
  refine ⟨_,keepDup hx,?_⟩
  subst n
  simp [hw]

theorem nextState {n k : Nat} {z : Word} {φ : Word → Word} {f : Choice}
    {L ds : List Word} {s : State}
    (sep : Apart f) (new : φ z ∉ L) (ad : Admits n φ f z)
    (tr : Tracks f L φ ds s) (bd : misses f (L ++ [φ z]) ≤ 7) :
    ∃ t ∈ advance (options n ds z) k s, Tracks f (L ++ [φ z]) φ ds t := by
  obtain ⟨le,used⟩ := tr
  have more : ∀ w ∈ unpack ds s.2, Used f (L ++ [φ z]) (φ w) := by
    intro w hw
    obtain ⟨t,ht,y,fy,h⟩ := used w hw
    exact ⟨t,List.mem_append_left _ ht,y,fy,h⟩
  cases eq : f (φ z) with
  | none =>
    have h : misses f (L ++ [φ z]) = misses f L + 1 := by simp [misses,eq]
    refine ⟨(s.1+1,s.2 &&& k),by simp [advance,show s.1 < 7 by omega],by simp only; omega,?_⟩
    exact fun w hw => more w (reduceMask hw)
  | some y =>
    obtain ⟨x,lx,wx,hx,lift⟩ := ad y eq
    have ok : s.2 &&& mask (delBall x) ds = 0 := by
      apply compatible
      intro w hw h
      obtain ⟨t,ht,u,fu,hu⟩ := used w hw
      exact sep t _ u y (by rintro rfl; contradiction) fu eq _ hu (lift w h)
    let t := (s.1,(s.2 ||| mask (delBall x) ds) &&& k)
    have mem : t ∈ (options n ds z).filterMap (fun b =>
        if s.2 &&& b = 0 then some (s.1, (s.2 ||| b) &&& k) else none) :=
      List.mem_filterMap.mpr ⟨_,optionMem lx wx hx ds,if_pos ok⟩
    refine ⟨t,by unfold advance; split <;> simp [mem],by simpa [t,misses,eq] using le,?_⟩
    intro w hw
    rcases mergeMask (reduceMask hw) with old|add
    · exact more w old
    exact ⟨φ z,by simp,y,eq,lift w (unmask add)⟩

theorem trace {n : Nat} {φ : Word → Word} {f : Choice} {ds : List Word}
    (sep : Apart f) (rs : Rows) (L : List Word) (xs : List State)
    (nd : (L ++ names φ rs).Nodup) (ad : ∀ r ∈ rs, Admits n φ f r.1)
    (bd : misses f (L ++ names φ rs) ≤ 7) (ini : ∃ s ∈ xs, Tracks f L φ ds s) :
    ∃ t ∈ run n ds rs xs, Tracks f (L ++ names φ rs) φ ds t := by
  induction rs generalizing L xs with
  | nil => simpa [names,run] using ini
  | cons r rs ih =>
    obtain ⟨z,k⟩ := r
    have eq : L ++ names φ ((z,k)::rs) = (L ++ [φ z]) ++ names φ rs := by simp [names]
    rw [eq] at nd bd ⊢
    obtain ⟨s,hs,tr⟩ := ini
    have fresh : φ z ∉ L := by
      intro h
      exact (List.nodup_append.mp (List.nodup_append.mp nd).1).2.2 _ h _ (by simp) rfl
    have bound : misses f (L ++ [φ z]) ≤ 7 := by
      simp only [misses,List.filter_append,List.length_append] at bd ⊢
      omega
    obtain ⟨t,ht,tt⟩ := nextState (k:=k) sep fresh (ad (z,k) (by simp)) tr bound
    rw [run]
    exact ih _ _ nd (fun r hr => ad r (by simp [hr])) bd
      ⟨t,keepState (List.mem_flatMap.mpr ⟨s,hs,ht⟩),tt⟩

theorem pass {a : Case} {start goal : List State} {φ : Word → Word} {f : Choice}
    {L : List Word} (ok : testScan a start goal = true) (sep : Apart f)
    (nd : (L ++ names φ a.rows).Nodup) (ad : ∀ r ∈ a.rows, Admits a.n φ f r.1)
    (bd : misses f (L ++ names φ a.rows) ≤ 7)
    (ini : ∃ s ∈ start, Tracks f L φ a.before s) :
    ∃ t ∈ goal, Tracks f (L ++ names φ a.rows) φ a.after t := by
  obtain ⟨s,hs,le,su⟩ := ini
  obtain ⟨v,hv,vl,vu⟩ := trace (ds:=a.dict) sep a.rows L (start.map a.init) nd ad bd
    ⟨a.init s,List.mem_map.mpr ⟨s,hs,rfl⟩,le,fun w hw => su w (unmask hw)⟩
  obtain ⟨t,ht,cv⟩ := List.any_eq_true.mp (List.all_eq_true.mp ok v hv)
  have pair : t.1 ≤ v.1 ∧ t.2 &&& v.2 = t.2 := of_decide_eq_true cv
  exact ⟨t,ht,Nat.le_trans pair.1 vl,fun w hw => vu w (restrictMask pair.2 hw)⟩

end Packing.Scan
