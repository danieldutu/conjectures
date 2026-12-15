-- Lower-bound construction for the eighth cutoff, all n ≥ 7.
-- Scope: the explicit code {0^n} ∪ T_{n+8} ∪ four sum-7 words has
-- q(n+8) - 14 words and pairwise disjoint single-deletion balls.
-- No upper-bound (optimality) claim is made here.
-- q(m) is defined as the number of length-m Bool words of position sum m
-- (subsets of {1, ..., m} summing to m, i.e. partitions of m into
-- distinct parts). Counts use the recurrence extending by the last bit.

def weight : List Bool → Nat
  | [] => 0
  | b :: t => (if b then 1 else 0) + weight t

/-- Position sum: positions are 1-indexed from the front. -/
def wsum : List Bool → Nat
  | [] => 0
  | b :: t => (if b then 1 else 0) + wsum t + weight t

def ins : Nat → Bool → List Bool → List Bool
  | 0, b, z => b :: z
  | _ + 1, b, [] => [b]
  | p + 1, b, x :: t => x :: ins p b t

def del : Nat → List Bool → List Bool
  | _, [] => []
  | 0, _ :: t => t
  | p + 1, x :: t => x :: del p t

/-- Sum increment when inserting bit `b` at position `p` (0-indexed). -/
def inc (p : Nat) (b : Bool) (z : List Bool) : Nat :=
  (if b then p + 1 else 0) + weight (z.drop p)

def delBall (w : List Bool) : List (List Bool) :=
  (List.range w.length).map (fun p => del p w)

def wordsOfLen : Nat → List (List Bool)
  | 0 => [[]]
  | m + 1 =>
      (wordsOfLen m).map (fun w => w ++ [false]) ++
        (wordsOfLen m).map (fun w => w ++ [true])

def countWords (len s : Nat) : Nat :=
  ((wordsOfLen len).filter (fun w => decide (wsum w = s))).length

def q (m : Nat) : Nat := countWords m m

theorem weight_append (a b : List Bool) :
    weight (a ++ b) = weight a + weight b := by
  induction a with
  | nil => simp [weight]
  | cons x t ih =>
      simp only [List.cons_append, weight, ih]
      omega

theorem weight_le_length (a : List Bool) : weight a ≤ a.length := by
  induction a with
  | nil => simp [weight]
  | cons x t ih =>
      simp only [weight, List.length_cons]
      cases x <;> simp <;> omega

theorem wsum_append (a b : List Bool) :
    wsum (a ++ b) = wsum a + wsum b + a.length * weight b := by
  induction a with
  | nil => simp [wsum]
  | cons x t ih =>
      simp only [List.cons_append, wsum, List.length_cons, weight_append, ih,
        Nat.add_mul, Nat.one_mul]
      omega

theorem weight_eq_zero_all_false {a : List Bool} (h : weight a = 0) :
    ∀ x ∈ a, x = false := by
  induction a with
  | nil => simp
  | cons x t ih =>
      simp only [weight] at h
      cases x with
      | false =>
          rw [if_neg (by simp)] at h
          simp only [Nat.zero_add] at h
          intro y hy
          simp only [List.mem_cons] at hy
          rcases hy with rfl | hy
          · rfl
          · exact ih h y hy
      | true => simp at h

theorem weight_eq_length_all_true {a : List Bool} (h : weight a = a.length) :
    ∀ x ∈ a, x = true := by
  induction a with
  | nil => simp
  | cons x t ih =>
      simp only [weight, List.length_cons] at h
      cases x with
      | true =>
          simp only [if_true] at h
          intro y hy
          simp only [List.mem_cons] at hy
          rcases hy with rfl | hy
          · rfl
          · exact ih (by omega) y hy
      | false =>
          rw [if_neg (by simp), Nat.zero_add] at h
          have hle := weight_le_length t
          omega

theorem cons_eq_append_singleton_of_all_eq {b : Bool} {a : List Bool}
    (h : ∀ x ∈ a, x = b) : b :: a = a ++ [b] := by
  induction a with
  | nil => simp
  | cons x t ih =>
      have hx : x = b := h x (by simp)
      have ht : ∀ y ∈ t, y = b := fun y hy => h y (by simp [hy])
      simp only [List.cons_append]
      rw [← ih ht, hx]

theorem length_ins {p : Nat} {b : Bool} {z : List Bool} (hp : p ≤ z.length) :
    (ins p b z).length = z.length + 1 := by
  induction z generalizing p with
  | nil =>
      have : p = 0 := by simp at hp ⊢; omega
      subst this
      simp [ins]
  | cons x t ih =>
      cases p with
      | zero => simp [ins]
      | succ p =>
          have hp' : p ≤ t.length := by
            simp only [List.length_cons] at hp
            omega
          simp only [ins, List.length_cons, ih hp']

theorem weight_ins (p : Nat) (b : Bool) (z : List Bool) :
    weight (ins p b z) = weight z + (if b then 1 else 0) := by
  induction z generalizing p with
  | nil => cases p <;> simp [ins, weight]
  | cons x t ih =>
      cases p with
      | zero => simp [ins, weight]; omega
      | succ p =>
          simp only [ins, weight, ih]
          omega

theorem wsum_ins {p : Nat} {b : Bool} {z : List Bool} (hp : p ≤ z.length) :
    wsum (ins p b z) = wsum z + inc p b z := by
  induction z generalizing p with
  | nil =>
      have : p = 0 := by simp at hp ⊢; omega
      subst this
      cases b <;> simp [ins, wsum, weight, inc]
  | cons x t ih =>
      cases p with
      | zero =>
          cases b <;> simp [ins, wsum, inc] <;> omega
      | succ p =>
          have hp' : p ≤ t.length := by
            simp only [List.length_cons] at hp
            omega
          have h1 := ih hp'
          have h2 := weight_ins p b t
          have hins : ins (p + 1) b (x :: t) = x :: ins p b t := by simp [ins]
          rw [hins]
          simp only [wsum, inc, List.drop_succ_cons]
          rw [h1, h2]
          cases b <;> simp [inc] <;> omega

theorem ins_take_drop {p : Nat} {b : Bool} {z : List Bool} (hp : p ≤ z.length) :
    ins p b z = z.take p ++ b :: z.drop p := by
  induction z generalizing p with
  | nil =>
      have : p = 0 := by simp at hp ⊢; omega
      subst this
      simp [ins]
  | cons x t ih =>
      cases p with
      | zero => simp [ins]
      | succ p =>
          have hp' : p ≤ t.length := by
            simp only [List.length_cons] at hp
            omega
          have hins : ins (p + 1) b (x :: t) = x :: ins p b t := by simp [ins]
          rw [hins, ih hp']
          simp [List.take_succ_cons, List.drop_succ_cons]

theorem take_split {p q : Nat} (hpq : p ≤ q) (z : List Bool) :
    z.take q = z.take p ++ (z.drop p).take (q - p) := by
  induction z generalizing p q with
  | nil => simp
  | cons x t ih =>
      cases p with
      | zero => simp
      | succ p =>
          cases q with
          | zero => omega
          | succ q =>
              have hpq' : p ≤ q := by omega
              have hsub : q + 1 - (p + 1) = q - p := by omega
              rw [hsub]
              simp only [List.take_succ_cons, List.drop_succ_cons,
                List.cons_append]
              rw [ih hpq']

theorem drop_split {p q : Nat} (hpq : p ≤ q) {z : List Bool} :
    z.drop p = (z.drop p).take (q - p) ++ z.drop q := by
  have h1 := List.take_append_drop (q - p) (z.drop p)
  have h2 : (z.drop p).drop (q - p) = z.drop q := by
    rw [List.drop_drop]
    congr 1
    omega
  rw [h2] at h1
  exact h1.symm

theorem inc_le {p : Nat} {b : Bool} {z : List Bool} (hp : p ≤ z.length) :
    inc p b z ≤ z.length + 1 := by
  have h1 : weight (z.drop p) ≤ z.length - p := by
    have hle := weight_le_length (z.drop p)
    rwa [List.length_drop] at hle
  have hb : (if b then p + 1 else 0) ≤ p + 1 := by
    cases b with
    | false => rw [if_neg (by simp)]; omega
    | true => simp
  simp only [inc]
  omega

/-- Two insertions into the same word at positions `p ≤ q` with equal
increments yield the same word. -/
theorem ins_eq_of_inc_eq_of_le {p q : Nat} {b b' : Bool} {z : List Bool}
    (hp : p ≤ z.length) (hpq : p ≤ q) (hq : q ≤ z.length)
    (hinc : inc p b z = inc q b' z) :
    ins p b z = ins q b' z := by
  have hlenmid0 : ((z.drop p).take (q - p)).length = q - p := by
    rw [List.length_take, List.length_drop]
    exact Nat.min_eq_left (by omega)
  have key : ∀ mid : List Bool,
      z.drop p = mid ++ z.drop q →
      z.take q = z.take p ++ mid →
      mid.length = q - p →
      ins p b z = ins q b' z := by
    intro mid hdrop htake hlenmid
    have hwsplit : weight (z.drop p) = weight mid + weight (z.drop q) := by
      rw [hdrop, weight_append]
    have hins_p : ins p b z = z.take p ++ (b :: mid ++ z.drop q) := by
      rw [ins_take_drop hp, hdrop, List.cons_append]
    have hins_q : ins q b' z = z.take p ++ (mid ++ b' :: z.drop q) := by
      rw [ins_take_drop hq, htake, List.append_assoc]
    have heq_of_all : ∀ {c : Bool}, (∀ x ∈ mid, x = c) →
        z.take p ++ (c :: mid ++ z.drop q) =
          z.take p ++ (mid ++ c :: z.drop q) := by
      intro c hc
      rw [cons_eq_append_singleton_of_all_eq hc]
      simp [List.append_assoc]
    cases b with
    | false =>
        cases b' with
        | false =>
            simp only [inc, Bool.false_eq_true, if_false, Nat.zero_add] at hinc
            have h0 : weight mid = 0 := by omega
            rw [hins_p, hins_q]
            exact heq_of_all (weight_eq_zero_all_false h0)
        | true =>
            simp only [inc, Bool.false_eq_true, if_false,
              if_true, Nat.zero_add] at hinc
            have hle := weight_le_length mid
            omega
    | true =>
        cases b' with
        | false =>
            simp only [inc, Bool.false_eq_true, if_false,
              if_true, Nat.zero_add] at hinc
            omega
        | true =>
            simp only [inc, if_true] at hinc
            have hlen : weight mid = mid.length := by omega
            rw [hins_p, hins_q]
            exact heq_of_all (weight_eq_length_all_true hlen)
  exact key _ (drop_split hpq) (take_split hpq z) hlenmid0

theorem ins_eq_of_wsum_eq {p q : Nat} {b b' : Bool} {z : List Bool}
    (hp : p ≤ z.length) (hq : q ≤ z.length)
    (hsum : wsum (ins p b z) = wsum (ins q b' z)) :
    ins p b z = ins q b' z := by
  have hinc : inc p b z = inc q b' z := by
    rw [wsum_ins hp, wsum_ins hq] at hsum
    omega
  have hle : p ≤ q ∨ q ≤ p := by omega
  rcases hle with h | h
  · exact ins_eq_of_inc_eq_of_le hp h hq hinc
  · exact (ins_eq_of_inc_eq_of_le hq h hp hinc.symm).symm

theorem exists_ins_of_del (w : List Bool) (p : Nat) (hp : p < w.length) :
    ∃ b, w = ins p b (del p w) ∧ p ≤ (del p w).length := by
  induction w generalizing p with
  | nil => simp at hp
  | cons x t ih =>
      cases p with
      | zero =>
          refine ⟨x, by simp [ins, del], by simp [del]⟩
      | succ p =>
          have hp' : p < t.length := by
            simp only [List.length_cons] at hp
            omega
          obtain ⟨b, hb1, hb2⟩ := ih p hp'
          have hdel : del (p + 1) (x :: t) = x :: del p t := by simp [del]
          refine ⟨b, ?_, ?_⟩
          · rw [hdel]
            have hins : ins (p + 1) b (x :: del p t) = x :: ins p b (del p t) := by
              simp [ins]
            rw [hins]
            exact congrArg _ hb1
          · rw [hdel]
            simp only [List.length_cons]
            omega

theorem exists_ins_of_mem_delBall {w z : List Bool} (hz : z ∈ delBall w) :
    ∃ p b, p ≤ z.length ∧ w = ins p b z := by
  rw [delBall, List.mem_map] at hz
  obtain ⟨p, hp_mem, hp_eq⟩ := hz
  rw [List.mem_range] at hp_mem
  obtain ⟨b, hb1, hb2⟩ := exists_ins_of_del w p hp_mem
  rw [hp_eq] at hb1 hb2
  exact ⟨p, b, hb2, hb1⟩

theorem mem_wordsOfLen_length {m : Nat} {w : List Bool}
    (hw : w ∈ wordsOfLen m) : w.length = m := by
  induction m generalizing w with
  | zero =>
      simp [wordsOfLen] at hw
      subst hw
      simp
  | succ m ih =>
      simp only [wordsOfLen, List.mem_append, List.mem_map] at hw
      rcases hw with ⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩ <;>
        simp [List.length_append, ih hu]

theorem filter_congr_mem {α : Type} {l : List α} {p q : α → Bool}
    (h : ∀ x ∈ l, p x = q x) : l.filter p = l.filter q := by
  induction l with
  | nil => rfl
  | cons a t ih =>
      have ha : p a = q a := h a (by simp)
      have ht : ∀ x ∈ t, p x = q x := fun x hx => h x (by simp [hx])
      rw [List.filter_cons, List.filter_cons, ha, ih ht]

theorem filter_length_map {α β : Type} (l : List α) (f : α → β)
    (p : β → Bool) :
    (l.map f |>.filter p).length = (l.filter (fun x => p (f x))).length := by
  induction l with
  | nil => rfl
  | cons a t ih =>
      cases hpa : p (f a) with
      | false => simp [hpa, ih]
      | true => simp [hpa, ih]

/-- Last-bit recurrence for word counts. -/
theorem countWords_succ (m s : Nat) :
    countWords (m + 1) s =
      countWords m s + (if m + 1 ≤ s then countWords m (s - (m + 1)) else 0) := by
  have hwords : wordsOfLen (m + 1) =
      (wordsOfLen m).map (fun w => w ++ [false]) ++
        (wordsOfLen m).map (fun w => w ++ [true]) := by
    simp [wordsOfLen]
  have hfalse : (wordsOfLen m).filter (fun w => decide (wsum (w ++ [false]) = s)) =
      (wordsOfLen m).filter (fun w => decide (wsum w = s)) := by
    apply filter_congr_mem
    intro w hw
    have hlen : w.length = m := mem_wordsOfLen_length hw
    have hsum : wsum (w ++ [false]) = wsum w := by
      rw [wsum_append]
      simp [wsum, weight, hlen]
    rw [hsum]
  have hsum_true : ∀ w ∈ wordsOfLen m,
      wsum (w ++ [true]) = wsum w + (m + 1) := by
    intro w hw
    have hlen : w.length = m := mem_wordsOfLen_length hw
    rw [wsum_append]
    simp [wsum, weight, hlen]
    omega
  have htrue : (wordsOfLen m).filter (fun w => decide (wsum (w ++ [true]) = s)) =
      if m + 1 ≤ s then
        (wordsOfLen m).filter (fun w => decide (wsum w = s - (m + 1)))
      else [] := by
    by_cases hs : m + 1 ≤ s
    · rw [if_pos hs]
      apply filter_congr_mem
      intro w hw
      rw [hsum_true w hw]
      by_cases h : wsum w + (m + 1) = s
      · have h2 : wsum w = s - (m + 1) := by omega
        rw [show decide (wsum w + (m + 1) = s) = true from by simp [h],
          show decide (wsum w = s - (m + 1)) = true from by simp [h2]]
      · have h2 : ¬ (wsum w = s - (m + 1)) := by
          intro hc
          apply h
          omega
        simp [h, h2]
    · rw [if_neg hs]
      have heq : (wordsOfLen m).filter
            (fun w => decide (wsum (w ++ [true]) = s)) =
          (wordsOfLen m).filter (fun _ => false) := by
        apply filter_congr_mem
        intro w hw
        rw [hsum_true w hw]
        have hne : ¬ (wsum w + (m + 1) = s) := by omega
        simp [hne]
      rw [heq]
      simp
  by_cases hs : m + 1 ≤ s <;>
    simp [countWords, hwords, filter_length_map, hfalse, htrue, hs]

theorem countWords_eq_q_of_le {len s : Nat} (h : s ≤ len) :
    countWords len s = q s := by
  have key : ∀ d : Nat, countWords (s + d) s = q s := by
    intro d
    induction d with
    | zero => simp [q]
    | succ d ih =>
        have hstep : s + (d + 1) = (s + d) + 1 := by omega
        rw [hstep, countWords_succ]
        have hnot : ¬ ((s + d) + 1 ≤ s) := by omega
        rw [if_neg hnot, Nat.add_zero]
        exact ih
  have hlen : len = s + (len - s) := by omega
  rw [hlen]
  exact key _

theorem q_zero : q 0 = 1 := by decide
theorem q_one : q 1 = 1 := by decide
theorem q_two : q 2 = 1 := by decide
theorem q_three : q 3 = 2 := by decide
theorem q_four : q 4 = 2 := by decide
theorem q_five : q 5 = 3 := by decide
theorem q_six : q 6 = 4 := by decide
theorem q_seven : q 7 = 5 := by decide

theorem countWords_add_eight {n : Nat} (hn : 7 ≤ n) :
    countWords (n + 8) (n + 8) = countWords n (n + 8) + 19 := by
  have step : ∀ k : Nat, k + 1 ≤ n + 8 →
      countWords (k + 1) (n + 8) =
        countWords k (n + 8) + countWords k (n + 8 - (k + 1)) := by
    intro k hk
    rw [countWords_succ, if_pos hk]
  have e1 : countWords (n + 1) (n + 8) =
      countWords n (n + 8) + countWords n 7 := by
    have h := step n (by omega)
    have hs : n + 8 - (n + 1) = 7 := by omega
    rwa [hs] at h
  have e2 : countWords (n + 2) (n + 8) =
      countWords (n + 1) (n + 8) + countWords (n + 1) 6 := by
    have h := step (n + 1) (by omega)
    have hs : n + 8 - (n + 1 + 1) = 6 := by omega
    rw [hs] at h
    exact h
  have e3 : countWords (n + 3) (n + 8) =
      countWords (n + 2) (n + 8) + countWords (n + 2) 5 := by
    have h := step (n + 2) (by omega)
    have hs : n + 8 - (n + 2 + 1) = 5 := by omega
    rw [hs] at h
    exact h
  have e4 : countWords (n + 4) (n + 8) =
      countWords (n + 3) (n + 8) + countWords (n + 3) 4 := by
    have h := step (n + 3) (by omega)
    have hs : n + 8 - (n + 3 + 1) = 4 := by omega
    rw [hs] at h
    exact h
  have e5 : countWords (n + 5) (n + 8) =
      countWords (n + 4) (n + 8) + countWords (n + 4) 3 := by
    have h := step (n + 4) (by omega)
    have hs : n + 8 - (n + 4 + 1) = 3 := by omega
    rw [hs] at h
    exact h
  have e6 : countWords (n + 6) (n + 8) =
      countWords (n + 5) (n + 8) + countWords (n + 5) 2 := by
    have h := step (n + 5) (by omega)
    have hs : n + 8 - (n + 5 + 1) = 2 := by omega
    rw [hs] at h
    exact h
  have e7 : countWords (n + 7) (n + 8) =
      countWords (n + 6) (n + 8) + countWords (n + 6) 1 := by
    have h := step (n + 6) (by omega)
    have hs : n + 8 - (n + 6 + 1) = 1 := by omega
    rw [hs] at h
    exact h
  have e8 : countWords (n + 8) (n + 8) =
      countWords (n + 7) (n + 8) + countWords (n + 7) 0 := by
    have h := step (n + 7) (by omega)
    have hs : n + 8 - (n + 7 + 1) = 0 := by omega
    rw [hs] at h
    exact h
  have t1 : countWords n 7 = 5 := by
    rw [countWords_eq_q_of_le (show 7 ≤ n by omega), q_seven]
  have t2 : countWords (n + 1) 6 = 4 := by
    rw [countWords_eq_q_of_le (show 6 ≤ n + 1 by omega), q_six]
  have t3 : countWords (n + 2) 5 = 3 := by
    rw [countWords_eq_q_of_le (show 5 ≤ n + 2 by omega), q_five]
  have t4 : countWords (n + 3) 4 = 2 := by
    rw [countWords_eq_q_of_le (show 4 ≤ n + 3 by omega), q_four]
  have t5 : countWords (n + 4) 3 = 2 := by
    rw [countWords_eq_q_of_le (show 3 ≤ n + 4 by omega), q_three]
  have t6 : countWords (n + 5) 2 = 1 := by
    rw [countWords_eq_q_of_le (show 2 ≤ n + 5 by omega), q_two]
  have t7 : countWords (n + 6) 1 = 1 := by
    rw [countWords_eq_q_of_le (show 1 ≤ n + 6 by omega), q_one]
  have t8 : countWords (n + 7) 0 = 1 := by
    rw [countWords_eq_q_of_le (show 0 ≤ n + 7 by omega), q_zero]
  omega

theorem weight_replicate_false (k : Nat) :
    weight (List.replicate k false) = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [List.replicate_succ, weight, ih]

theorem wsum_replicate_false (k : Nat) :
    wsum (List.replicate k false) = 0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
      simp [List.replicate_succ, wsum, ih, weight_replicate_false]

/-- The four sum-7 words, by supports (1,6), (2,5), (3,4), (1,2,4). -/
def specials (n : Nat) : List (List Bool) :=
  [ [true, false, false, false, false, true] ++ List.replicate (n - 6) false,
    [false, true, false, false, true] ++ List.replicate (n - 5) false,
    [false, false, true, true] ++ List.replicate (n - 4) false,
    [true, true, false, true] ++ List.replicate (n - 4) false ]

theorem specials_mem {n : Nat} (hn : 7 ≤ n) {w : List Bool}
    (hw : w ∈ specials n) :
    w.length = n ∧ wsum w = 7 ∧ 2 ≤ weight w := by
  simp only [specials, List.mem_cons] at hw
  simp at hw
  rcases hw with rfl | rfl | rfl | rfl <;>
    refine ⟨?_, ?_, ?_⟩ <;>
    simp [wsum, weight, weight_replicate_false, wsum_replicate_false] <;>
    omega

/-- The sum-(n+8) layer at length n. -/
def layer (n : Nat) : List (List Bool) :=
  (wordsOfLen n).filter (fun w => decide (wsum w = n + 8))

/-- The construction: the zero word, the layer, and the four specials. -/
def code (n : Nat) : List (List Bool) :=
  List.replicate n false :: (layer n ++ specials n)

theorem code_length {n : Nat} (hn : 7 ≤ n) :
    (code n).length = q (n + 8) - 14 := by
  have hlen : (code n).length = countWords n (n + 8) + 5 := by
    simp only [code, layer, specials, countWords, List.length_cons,
      List.length_append, List.length_nil]
  have hcount := countWords_add_eight hn
  have hq : q (n + 8) = countWords (n + 8) (n + 8) := rfl
  omega

theorem mem_code {n : Nat} (hn : 7 ≤ n) {w : List Bool} (hw : w ∈ code n) :
    w = List.replicate n false ∨
      (w.length = n ∧ wsum w = n + 8) ∨
      (w.length = n ∧ wsum w = 7 ∧ 2 ≤ weight w) := by
  simp only [code, List.mem_cons] at hw
  rcases hw with rfl | hw
  · exact Or.inl rfl
  · rw [List.mem_append] at hw
    rcases hw with hw | hw
    · refine Or.inr (Or.inl ⟨?_, ?_⟩)
      · have hmem : w ∈ wordsOfLen n := by
          simp only [layer, List.mem_filter] at hw
          exact hw.1
        exact mem_wordsOfLen_length hmem
      · simp only [layer, List.mem_filter] at hw
        have hdec := hw.2
        simp at hdec
        exact hdec
    · exact Or.inr (Or.inr (specials_mem hn hw))

theorem code_packing {n : Nat} (hn : 7 ≤ n) :
    ∀ x ∈ code n, ∀ y ∈ code n, x ≠ y →
      ∀ z ∈ delBall x, z ∉ delBall y := by
  intro x hx y hy hxy z hz_x hz_y
  obtain ⟨p, b, hp, hxrep⟩ := exists_ins_of_mem_delBall hz_x
  obtain ⟨p', b', hp', hyrep⟩ := exists_ins_of_mem_delBall hz_y
  have hsumx : wsum x = wsum z + inc p b z := by
    rw [hxrep]; exact wsum_ins hp
  have hsumy : wsum y = wsum z + inc p' b' z := by
    rw [hyrep]; exact wsum_ins hp'
  have hincx : inc p b z ≤ z.length + 1 := inc_le hp
  have hincy : inc p' b' z ≤ z.length + 1 := inc_le hp'
  have hwx : weight x = weight z + (if b then 1 else 0) := by
    rw [hxrep]; exact weight_ins p b z
  have hwy : weight y = weight z + (if b' then 1 else 0) := by
    rw [hyrep]; exact weight_ins p' b' z
  have hbit : (if b then 1 else 0) ≤ 1 := by cases b <;> simp
  have hbit' : (if b' then 1 else 0) ≤ 1 := by cases b' <;> simp
  have hlen_of_mem : ∀ w ∈ code n, w.length = n := by
    intro w hw
    rcases mem_code hn hw with rfl | ⟨h, -⟩ | ⟨h, -, -⟩
    · exact List.length_replicate
    · exact h
    · exact h
  have hxlen : x.length = n := hlen_of_mem x hx
  have hzlen : z.length + 1 = n := by
    have h1 : x.length = z.length + 1 := by
      rw [hxrep]; exact length_ins hp
    omega
  rcases mem_code hn hx with rfl | ⟨-, hxsum⟩ | ⟨-, hxsum, hxwt⟩
  · rcases mem_code hn hy with rfl | ⟨-, hysum⟩ | ⟨-, hysum, hywt⟩
    · exact hxy rfl
    · have hx0 : wsum (List.replicate n false) = 0 := wsum_replicate_false n
      omega
    · have hx0 : weight (List.replicate n false) = 0 := weight_replicate_false n
      omega
  · rcases mem_code hn hy with rfl | ⟨-, hysum⟩ | ⟨-, hysum, hywt⟩
    · have hy0 : wsum (List.replicate n false) = 0 := wsum_replicate_false n
      omega
    · have hsum_eq : wsum (ins p b z) = wsum (ins p' b' z) := by
        rw [← hxrep, ← hyrep, hxsum, hysum]
      have heq := ins_eq_of_wsum_eq hp hp' hsum_eq
      exact hxy (by rw [hxrep, hyrep]; exact heq)
    · omega
  · rcases mem_code hn hy with rfl | ⟨-, hysum⟩ | ⟨-, hysum, hywt⟩
    · have hy0 : weight (List.replicate n false) = 0 :=
        weight_replicate_false n
      omega
    · omega
    · have hsum_eq : wsum (ins p b z) = wsum (ins p' b' z) := by
        rw [← hxrep, ← hyrep, hxsum, hysum]
      have heq := ins_eq_of_wsum_eq hp hp' hsum_eq
      exact hxy (by rw [hxrep, hyrep]; exact heq)

/-- All-n lower bound: a deletion-disjoint code of length `q (n+8) - 14`. -/
theorem lower_bound {n : Nat} (hn : 7 ≤ n) :
    q (n + 8) - 14 ≤ (code n).length ∧
      ∀ x ∈ code n, ∀ y ∈ code n, x ≠ y →
        ∀ z ∈ delBall x, z ∉ delBall y := by
  constructor
  · rw [code_length hn]
    omega
  · exact code_packing hn
