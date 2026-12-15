import Std
namespace Packing
abbrev Groups := List (List Nat)
def free (x y : Nat) := x &&& y = 0

def Covers (gs : Groups) (xs : List Nat) := ∀ x ∈ xs, ∃ g ∈ gs, x ∈ g
def Cliques (gs : Groups) := ∀ g ∈ gs, ∀ x ∈ g, ∀ y ∈ g, ¬ free x y

def prune (x : Nat) (gs : Groups) :=
  gs.map fun g => g.filter fun y => x &&& y == 0

theorem shrink {gs : Groups} (h : Cliques gs) (x : Nat) : Cliques (prune x gs) := by
  intro g hg
  obtain ⟨l,hl,rfl⟩ := List.mem_map.mp hg
  exact fun a ha b hb => h l hl a (List.mem_filter.mp ha).1 b (List.mem_filter.mp hb).1

theorem take {gs : Groups} {g : List Nat} (cg : ∀ x ∈ g, ∀ y ∈ g, ¬ free x y)
    {xs : List Nat} (hw : xs.Pairwise free) (cv : Covers (g::gs) xs)
    {x : Nat} (hx : x ∈ xs) (gx : x ∈ g) :
    ∃ ys, ys.Pairwise free ∧ Covers (prune x gs) ys ∧ xs.length = ys.length + 1 := by
  obtain ⟨a,b,rfl⟩ := List.append_of_mem hx
  simp only [List.pairwise_append,List.pairwise_cons] at hw
  refine ⟨a++b, List.pairwise_append.mpr ⟨hw.1,hw.2.1.2,
    fun u hu v hv => hw.2.2 u hu v (by simp [hv])⟩, ?_, by simp; omega⟩
  intro y hy
  have ok : free x y := by
    rcases List.mem_append.mp hy with h|h
    · unfold free; rw [Nat.and_comm]; exact hw.2.2 _ h x (by simp)
    · exact hw.2.1.1 y h
  obtain ⟨l,hl,ey⟩ := cv y (by simpa using
    (show y ∈ a ∨ y = x ∨ y ∈ b from (List.mem_append.mp hy).imp_right Or.inr))
  rcases List.mem_cons.mp hl with rfl|h
  · exact False.elim (cg x gx y ey ok)
  exact ⟨_,List.mem_map.mpr ⟨l,h,rfl⟩,List.mem_filter.mpr ⟨ey,beq_iff_eq.mpr ok⟩⟩

theorem skip {gs : Groups} {g : List Nat} {xs : List Nat} (cv : Covers (g::gs) xs)
    (none : ¬∃ x ∈ xs, x ∈ g) : Covers gs xs := by
  intro x hx
  obtain ⟨l,hl,e⟩ := cv x hx
  rcases List.mem_cons.mp hl with rfl|h
  · exact False.elim (none ⟨x,hx,e⟩)
  exact ⟨l,h,e⟩

theorem simple {gs : Groups} {xs : List Nat} (h : Cliques gs) (cv : Covers gs xs)
    (hw : xs.Pairwise free) : xs.length ≤ gs.length := by
  induction n : gs.length generalizing gs xs with
  | zero =>
    cases gs with
    | nil =>
      cases xs with
      | nil => simp
      | cons a t => obtain ⟨l,hl,_⟩ := cv a (by simp); contradiction
    | cons => simp at n
  | succ n ih =>
    cases gs with
    | nil => contradiction
    | cons g gs =>
      simp only [List.length_cons,Nat.succ.injEq] at n
      have hh : Cliques gs := fun l hl => h l (by simp [hl])
      by_cases existsX : ∃ x ∈ xs, x ∈ g
      · obtain ⟨x,hx,gx⟩ := existsX
        obtain ⟨ys,hy,cy,e⟩ := take (h g (by simp)) hw cv hx gx
        have := ih (shrink hh x) cy hy (by simp [prune,n])
        omega
      · exact Nat.le_succ_of_le (ih hh (skip cv existsX) hw n)

def pick (gs : Groups) := gs.foldl (fun g l => if l.length < g.length then l else g) (gs.headD [])
def search : Nat → Nat → Groups → Bool
  | 0, k, gs => decide (gs.length ≤ k)
  | fuel+1, k, gs =>
    if gs.length ≤ k then true else
    let g := pick gs
    let rest := gs.erase g
    search fuel k rest && g.all (fun x =>
      decide (0 < k) && search fuel (k-1) (prune x rest))


theorem sound {fuel k : Nat} {gs : Groups} {xs : List Nat}
    (h : Cliques gs) (cv : Covers gs xs) (hw : xs.Pairwise free)
    (ok : search fuel k gs = true) : xs.length ≤ k := by
  induction fuel generalizing k gs xs with
  | zero => exact Nat.le_trans (simple h cv hw) (of_decide_eq_true ok)
  | succ fuel ih =>
    rw [search] at ok
    split at ok
    · next le => exact Nat.le_trans (simple h cv hw) le
    let g := pick gs
    let rest := gs.erase g
    have hh : Cliques rest := fun l hl => h l (List.erase_subset hl)
    have cv' : Covers (g::rest) xs := by
      intro x hx
      obtain ⟨l,hl,e⟩ := cv x hx
      by_cases same : l = g
      · exact ⟨l,by simp [same],e⟩
      exact ⟨l,List.mem_cons_of_mem _ ((List.mem_erase_of_ne same).mpr hl),e⟩
    rw [Bool.and_eq_true] at ok
    by_cases active : ∃ x ∈ xs, x ∈ g
    · have hp : g ∈ gs := by
        have aux (ls : Groups) (a : List Nat) (ha : a ∈ gs) (sub : ls ⊆ gs) :
            ls.foldl (fun g l => if l.length < g.length then l else g) a ∈ gs := by
          induction ls generalizing a with
          | nil => exact ha
          | cons b ls hi =>
            apply hi
            · dsimp only; split
              · exact sub (by simp)
              · exact ha
            · exact fun _ e => sub (by simp [e])
        apply aux gs _ _ (by exact fun _ e => e)
        cases gs <;> simp_all [List.headD]
      obtain ⟨x,hx,gx⟩ := active
      obtain ⟨ys,hy,cy,e⟩ := take (h g hp) hw cv' hx gx
      have ho := List.all_eq_true.mp ok.2 x gx
      rw [Bool.and_eq_true,decide_eq_true_eq] at ho
      have := ih (shrink hh x) cy hy ho.2
      omega
    · exact ih hh (skip cv' active) hw ok.1
end Packing
