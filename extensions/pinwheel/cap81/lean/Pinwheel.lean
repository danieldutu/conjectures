import Std

/-! Seven labelled jobs in nondecreasing deadline order. -/
namespace Pinwheel
abbrev Job := Fin 7
abbrev Vec := Job → Nat
abbrev Schedule := Nat → Job
def Feasible (d : Vec) : Prop :=
  ∃ w : Schedule, ∀ (t : Nat) (i : Job), ∃ k < d i, w (t+k) = i

def clip (K : Nat) (d : Vec) : Vec := fun i => min K (d i)
def Sorted (d : Vec) := ∀ i j, i ≤ j → d i ≤ d j
def boundary (g : Nat) : Vec := fun i => [3,5,7,7,17,53,g][i.val]!

theorem mono {d e : Vec} (h : Feasible d) (le : ∀ i, d i ≤ e i) : Feasible e := by
  obtain ⟨w, hw⟩ := h
  refine ⟨w, fun t i => ?_⟩
  obtain ⟨k, hk, eq⟩ := hw t i
  exact ⟨k, Nat.lt_of_lt_of_le hk (le i), eq⟩

def every (n : Nat) (p : Nat → Bool) := Nat.all n (fun i _ => p i)
theorem every_spec {n : Nat} {p : Nat → Bool} :
    every n p = true ↔ ∀ i < n, p i = true := by
  induction n with
  | zero => simp [every]
  | succ n ih =>
    change (Nat.all (n+1) (fun i _ => p i)) = true ↔ _
    rw [Nat.all_succ, Bool.and_eq_true]
    change every n p = true ∧ p n = true ↔ _
    rw [ih]
    exact ⟨fun ⟨a,b⟩ i hi => if e : i = n then e.symm ▸ b else a i (by omega),
      fun h => ⟨fun i hi => h i (by omega), h n (by omega)⟩⟩

def jobs (p : Job → Bool) := (List.finRange 7).all p
theorem jobs_spec {p : Job → Bool} : jobs p = true ↔ ∀ i, p i = true := by
  have h : ∀ i : Fin 7, i ∈ List.finRange 7 := by decide
  simp [jobs, h]

def age (w : Schedule) (i : Job) : Nat → Nat
  | 0 => 0
  | t+1 => if w t = i then 0 else age w i t + 1

theorem age_lt {d : Vec} {w : Schedule}
    (hw : ∀ t i, ∃ k < d i, w (t+k) = i) (i : Job) (t : Nat) : age w i t < d i := by
  have grow (s n : Nat) : age w i (s+n) ≤ age w i s + n := by
    induction n with
    | zero => simp
    | succ n ih => rw [Nat.add_succ, age]; split <;> omega
  by_cases h : t < d i
  · have := grow 0 t
    simp [age] at this
    omega
  obtain ⟨k,hk,eq⟩ := hw (t-d i) i
  have b := grow (t-d i+k+1) (d i-k-1)
  rw [show t-d i+k+1+(d i-k-1) = t by omega, show age w i (t-d i+k+1) = 0 by rw [age,if_pos eq]] at b
  omega

/- A block contains a finite ranking graph. Zero deadlines mean unconstrained
   coordinates. Every edge weakly decreases rank, strictly on service of job 6. -/
structure Block where
  q : Vec
  size : Nat
  x : Nat → Vec
  rank : Nat → Nat
  dest : Nat → Job → Nat

def step (x : Vec) (j : Job) : Vec := fun i => if j = i then 0 else x i + 1
def checkBlock (b : Block) : Bool :=
  decide (0 < b.size) &&
  jobs (fun i => decide (b.x 0 i ≤ step (fun _ => 0) 6 i)) &&
  every b.size fun r => jobs fun j =>
    let y := step (b.x r) j
    let s := b.dest r j
    if jobs (fun i => decide (b.q i ≠ 0 → y i < b.q i)) then
      decide (s < b.size ∧ b.rank s ≤ b.rank r ∧ (j = 6 → b.rank s < b.rank r)) &&
      jobs (fun i => decide (b.x s i ≤ y i))
    else true

theorem exclude (b : Block) (ok : checkBlock b = true) {d : Vec}
    (le : ∀ i, b.q i ≠ 0 → d i ≤ b.q i) : ¬ Feasible d := by
  rintro ⟨w,hw⟩
  simp only [checkBlock, Bool.and_eq_true, jobs_spec, every_spec, decide_eq_true_eq] at ok
  let Reach := fun t r => r < b.size ∧ ∀ i, b.x r i ≤ age w i t
  have advance (t r : Nat) (h : Reach t r) :
      ∃ s, Reach (t+1) s ∧ b.rank s ≤ b.rank r ∧ (w t = 6 → b.rank s < b.rank r) := by
    have yl (i : Job) : step (b.x r) (w t) i ≤ age w i (t+1) := by
      simp only [step, age]
      split
      · exact Nat.le_refl _
      · exact Nat.succ_le_succ (h.2 i)
    have valid : jobs (fun i => decide (b.q i ≠ 0 → step (b.x r) (w t) i < b.q i)) = true :=
      jobs_spec.mpr fun i => decide_eq_true fun hi =>
        Nat.lt_of_le_of_lt (yl i) (Nat.lt_of_lt_of_le (age_lt hw i _) (le i hi))
    have edge := ok.2 r h.1 (w t)
    simp only [jobs_spec, decide_eq_true_eq] at valid
    rw [if_pos valid] at edge
    simp only [Bool.and_eq_true, decide_eq_true_eq, jobs_spec] at edge
    exact ⟨_, ⟨edge.1.1, fun i => Nat.le_trans (edge.2 i) (yl i)⟩, edge.1.2⟩
  have walk (t r : Nat) (h : Reach t r) (k : Nat) :
      ∃ s, Reach (t+k) s ∧ b.rank s ≤ b.rank r := by
    induction k with
    | zero => exact ⟨r,h,Nat.le_refl _⟩
    | succ k ih =>
      obtain ⟨s,hs,ls⟩ := ih
      obtain ⟨u,hu,lu,_⟩ := advance _ _ hs
      exact ⟨u,hu,Nat.le_trans lu ls⟩
  have impossible (n : Nat) : ∀ t r, Reach t r → b.rank r < n → False := by
    induction n with
    | zero => intros; omega
    | succ n ih =>
      intro t r hr lr
      obtain ⟨k,_,eq⟩ := hw t 6
      obtain ⟨s,hs,ls⟩ := walk t r hr k
      obtain ⟨u,hu,_,lt⟩ := advance _ _ hs
      exact ih _ _ hu (by have := lt eq; omega)
  obtain ⟨t,_,eq⟩ := hw 0 6
  simp only [Nat.zero_add] at eq
  apply impossible (b.rank 0 + 1) (t+1) 0 _ (by omega)
  refine ⟨ok.1.1, fun i => Nat.le_trans (ok.1.2 i) ?_⟩
  simp only [step,age,eq]
  split <;> omega

def byte (a : ByteArray) (i : Nat) := (a[i]?.getD 0).toNat
def pair (a : ByteArray) (i : Nat) :=
  byte a i - 48 + 64 * (byte a (i+1) - 48)
def index (a : ByteArray) (i : Nat) := pair a i + 4096 * pair a (i+2)
def vector (a : ByteArray) (i : Nat) : Vec := fun j => byte a (i+j.val) - 33

def readBlock (header rows : ByteArray) (k : Nat) : Block :=
  let off := index header (15*k+7)
  let pos := fun r => 37*(off+r)
  { q := vector header (15*k)
    size := index header (15*k+11)
    x := fun r => vector rows (pos r)
    rank := fun r => pair rows (pos r+7)
    dest := fun r j => index rows (pos r+9+4*j.val) }
