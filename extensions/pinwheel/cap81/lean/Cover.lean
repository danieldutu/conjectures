import Pinwheel
namespace Pinwheel

structure Cycle where
  d : Vec
  period : Nat
  atSlot : Schedule

def readCycle (info letters : ByteArray) (k : Nat) : Cycle :=
  { d := vector info (15*k)
    period := index info (15*k+11)
    atSlot := fun j => Fin.ofNat 7 (byte letters (index info (15*k+7)+j) - 48) }

def checkCycle (c : Cycle) :=
  decide (0 < c.period) &&
  every c.period fun t => jobs fun i =>
    !(every (c.d i) fun k => decide (c.atSlot ((t+k)%c.period) ≠ i))

theorem cycle_ok (c : Cycle) (h : checkCycle c = true) : Feasible c.d := by
  simp only [checkCycle, Bool.and_eq_true, decide_eq_true_eq, every_spec, jobs_spec] at h
  refine ⟨fun t => c.atSlot (t%c.period), fun t i => ?_⟩
  have ht := h.2 (t%c.period) (Nat.mod_lt _ h.1) i
  apply Classical.byContradiction
  intro nope
  have bad : every (c.d i) (fun k => decide (c.atSlot ((t%c.period+k)%c.period) ≠ i)) = true := by
    apply every_spec.mpr
    intro k hk
    apply decide_eq_true
    rw [Nat.mod_add_mod]
    exact fun eq => nope ⟨k,hk,eq⟩
  rw [bad] at ht
  contradiction

def Inside (d lo hi : Vec) : Prop :=
  ∀ i : Job, i ≠ 6 → lo i ≤ min 81 (d i) ∧ min 81 (d i) ≤ hi i

def left (hi : Vec) (i : Job) (b : Nat) : Vec :=
  fun j => if j ≤ i then min (hi j) (b-1) else hi j
def right (lo : Vec) (i : Job) (b : Nat) : Vec :=
  fun j => if i ≤ j then max (lo j) b else lo j

structure Atlas where
  tree : ByteArray
  word : Nat → Cycle
  neg : Nat → Block
  nw : Nat
  nn : Nat

def visit (a : Atlas) : Nat → Nat → Vec → Vec → Bool
  | 0, _, _, _ => false
  | fuel+1, r, lo, hi =>
    let tag := byte a.tree (9*r)
    let b := index a.tree (9*r+1)
    if tag = 80 then
      decide (b < a.nw) && jobs fun j =>
        decide ((a.word b).d j ≤ 72 ∧ (j ≠ 6 → (a.word b).d j ≤ lo j))
    else if tag = 78 then
      decide (b < a.nn) && jobs fun j =>
        let q := (a.neg b).q j
        decide (q ≠ 0 → j ≠ 6 ∧ hi j < 81 ∧ hi j ≤ q)
    else if tag = 69 then
      jobs fun j => decide (j ≠ 6 → lo j = boundary 81 j ∧ hi j = lo j ∧ hi j < 81)
    else
      let i := Fin.ofNat 7 (tag-48)
      decide (i ≠ 6) &&
      visit a fuel (r+1) lo (left hi i b) &&
      visit a fuel (index a.tree (9*r+5)) (right lo i b) hi

theorem cover (a : Atlas)
    (pos : ∀ k < a.nw, checkCycle (a.word k) = true)
    (neg : ∀ k < a.nn, checkBlock (a.neg k) = true)
    {d : Vec} (sd : Sorted d) (hd : Feasible d) (big : 72 ≤ d 6)
    (fuel r : Nat) (lo hi : Vec) (box : Inside d lo hi)
    (ok : visit a fuel r lo hi = true) :
    Feasible (clip 72 d) ∨ (∀ i, i ≠ 6 → d i = boundary 81 i) := by
  induction fuel generalizing r lo hi with
  | zero => simp [visit] at ok
  | succ fuel ih =>
    rw [visit] at ok
    dsimp only at ok
    split at ok
    · simp only [Bool.and_eq_true, jobs_spec, decide_eq_true_eq] at ok
      left
      apply mono (cycle_ok _ (pos _ ok.1))
      intro i
      have h := ok.2 i
      unfold clip
      by_cases e : i = 6
      · subst i; omega
      have := box i e
      have := h.2 e
      omega
    split at ok
    · simp only [Bool.and_eq_true, jobs_spec, decide_eq_true_eq] at ok
      exfalso
      apply exclude _ (neg _ ok.1) _ hd
      intro i h
      obtain ⟨e,lt,le⟩ := ok.2 i h
      have := box i e
      omega
    split at ok
    · simp only [jobs_spec, decide_eq_true_eq] at ok
      right
      intro i e
      have := ok i e
      have := box i e
      omega
    simp only [Bool.and_eq_true, decide_eq_true_eq] at ok
    let i := Fin.ofNat 7 (byte a.tree (9*r)-48)
    let b := index a.tree (9*r+1)
    by_cases h : min 81 (d i) < b
    · refine ih _ _ _ ?_ ok.1.2
      intro j e
      have hj := box j e
      change _ ∧ _ ≤ left hi i b j
      unfold left
      split
      · next le => have := sd j i le; omega
      · exact hj
    · refine ih _ _ _ ?_ ok.2
      intro j e
      have hj := box j e
      change right lo i b j ≤ _ ∧ _
      unfold right
      split
      · next le => have := sd i j le; omega
      · exact hj
