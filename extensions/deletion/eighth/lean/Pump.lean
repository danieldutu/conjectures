import Injection
namespace Packing

def Z (k : Nat) : Word := List.replicate k false

def pump (c a : Nat) (w : Word) : Word := w.take c ++ Z a ++ w.drop c

def Ready (c : Nat) (w : Word) : Prop := (w.drop c).take 2 = [false, false]

def Opt (n : Nat) (z x : Word) : Prop :=
  x.length = n ∧ 2 ≤ weight x ∧ x ++ Z 7 ∈ delBall z

theorem pump_Z_length (k : Nat) : (Z k).length = k := by simp [Z]

theorem pump_Z_append_false (a : Nat) : Z a ++ [false] = false :: Z a := by
  induction a with
  | zero => rfl
  | succ a ih =>
    have h2 : Z (a + 1) = false :: Z a := by simp [Z, List.replicate_succ]
    rw [h2]
    simp only [List.cons_append]
    rw [ih]

theorem pump_Z_append_cons {a : Nat} {u : Word} :
    Z a ++ (false :: u) = false :: (Z a ++ u) := by
  induction a with
  | zero => rfl
  | succ a ih =>
    have h2 : Z (a + 1) = false :: Z a := by simp [Z, List.replicate_succ]
    rw [h2]
    simp only [List.cons_append, ih]

theorem pump_del_Z {k a : Nat} (h : k < a) : del k (Z a) = Z (a - 1) := by
  induction a generalizing k with
  | zero => exact absurd h (Nat.not_lt_zero k)
  | succ a ih =>
    cases k with
    | zero =>
      have h2 : Z (a + 1) = false :: Z a := by simp [Z, List.replicate_succ]
      rw [h2]
      simp [del]
    | succ k =>
      have h1 : del k (Z a) = Z (a - 1) := ih (by omega)
      have h2 : Z (a + 1) = false :: Z a := by simp [Z, List.replicate_succ]
      rw [h2]
      simp only [del]
      rw [h1]
      cases a with
      | zero => simp at h
      | succ a => simp [Z, List.replicate_succ]

theorem pump_length (c a : Nat) (w : Word) :
    (pump c a w).length = w.length + a := by
  have h := congrArg List.length (List.take_append_drop c w)
  simp only [List.length_append] at h
  simp only [pump, List.length_append, pump_Z_length]
  omega

theorem pump_weight (c a : Nat) (w : Word) : weight (pump c a w) = weight w := by
  have hz : weight (Z a) = 0 := weight_replicate_false a
  unfold pump
  rw [weight_append, weight_append, hz]
  simp only [Nat.add_zero, ← weight_append, List.take_append_drop]

theorem pump_del_append_left {p : Nat} {l r : Word} (hp : p < l.length) :
    del p (l ++ r) = del p l ++ r := by
  induction l generalizing p with
  | nil => simp at hp
  | cons b t ih =>
    cases p with
    | zero => rfl
    | succ p =>
      have hp' : p < t.length := by
        simp only [List.length_cons] at hp; omega
      simp only [del, List.cons_append, ih hp']

theorem pump_del_append_right (l r : Word) (p : Nat) :
    del (l.length + p) (l ++ r) = l ++ del p r := by
  induction l generalizing p with
  | nil => simp
  | cons b t ih =>
    have e : (b :: t).length + p = (t.length + p) + 1 := by
      simp only [List.length_cons]; omega
    rw [e]
    simp only [del, List.cons_append, ih]

theorem pump_length_del {w : Word} {p : Nat} (hp : p < w.length) :
    (del p w).length = w.length - 1 := by
  induction w generalizing p with
  | nil => simp at hp
  | cons b t ih =>
    cases p with
    | zero => simp [del]
    | succ p =>
      have hp' : p < t.length := by
        simp only [List.length_cons] at hp; omega
      simp only [del, List.length_cons, ih hp']
      omega

theorem pump_take_append_of_le (l r : Word) {n : Nat} (h : l.length ≤ n) :
    (l ++ r).take n = l ++ r.take (n - l.length) := by
  induction l generalizing n with
  | nil => simp
  | cons b t ih =>
    cases n with
    | zero => simp at h
    | succ n =>
      have h' : t.length ≤ n := by
        simp only [List.length_cons] at h; omega
      have e : n + 1 - (t.length + 1) = n - t.length := by omega
      simp only [List.length_cons, List.cons_append, List.take_succ_cons, e]
      rw [ih h']

theorem pump_drop_append_of_le (l r : Word) {n : Nat} (h : l.length ≤ n) :
    (l ++ r).drop n = r.drop (n - l.length) := by
  induction l generalizing n with
  | nil => simp
  | cons b t ih =>
    cases n with
    | zero => simp at h
    | succ n =>
      have h' : t.length ≤ n := by
        simp only [List.length_cons] at h; omega
      have e : n + 1 - (t.length + 1) = n - t.length := by omega
      simp only [List.length_cons, List.cons_append, List.drop_succ_cons, e]
      rw [ih h']

theorem pump_take_pump {c a n : Nat} {w : Word} (hc : c ≤ n) (hw : c ≤ w.length) :
    pump c a (w.take n) = (pump c a w).take (n + a) := by
  have hlen : (w.take c).length = c := by
    rw [List.length_take]; exact Nat.min_eq_left hw
  have e1 : (w.take n).take c = w.take c := by
    rw [List.take_take, Nat.min_eq_left hc]
  have e2 : (w.take n).drop c = (w.drop c).take (n - c) := List.drop_take
  have e3 : n + a - c - a = n - c := by omega
  calc pump c a (w.take n)
      = w.take c ++ Z a ++ (w.drop c).take (n - c) := by simp [pump, e1, e2]
    _ = (pump c a w).take (n + a) := by
        unfold pump
        simp only [List.append_assoc]
        rw [pump_take_append_of_le _ _ (show (w.take c).length ≤ n + a by
              rw [hlen]; omega), hlen,
          pump_take_append_of_le _ _ (show (Z a).length ≤ n + a - c by
              rw [pump_Z_length]; omega), pump_Z_length, e3]

theorem pump_drop_pump {c a n : Nat} {w : Word} (hc : c ≤ n) (hw : c ≤ w.length) :
    (pump c a w).drop (n + a) = w.drop n := by
  have hlen : (w.take c).length = c := by
    rw [List.length_take]; exact Nat.min_eq_left hw
  have e3 : n + a - c - a = n - c := by omega
  have e4 : c + (n - c) = n := by omega
  unfold pump
  simp only [List.append_assoc]
  rw [pump_drop_append_of_le _ _ (show (w.take c).length ≤ n + a by
        rw [hlen]; omega), hlen,
    pump_drop_append_of_le _ _ (show (Z a).length ≤ n + a - c by
        rw [pump_Z_length]; omega), pump_Z_length, e3, List.drop_drop, e4]

theorem pump_succ_cons {c a : Nat} {b : Bool} {t : Word} :
    pump (c + 1) a (b :: t) = b :: pump c a t := by
  simp [pump, List.take_succ_cons, List.drop_succ_cons]

theorem pump_exists_cons_of_take_one {l : Word} (h : l.take 1 = [false]) :
    ∃ u, l = false :: u := by
  cases l with
  | nil => simp at h
  | cons b t =>
    simp at h
    subst h
    exact ⟨t, rfl⟩

theorem pump_exists_cons_cons_of_take_two {l : Word}
    (h : l.take 2 = [false, false]) : ∃ u, l = false :: false :: u := by
  cases l with
  | nil => simp at h
  | cons b t =>
    cases t with
    | nil => simp at h
    | cons d u =>
      simp at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨u, rfl⟩

theorem pump_take_one_of_take_two {l : Word} (h : l.take 2 = [false, false]) :
    l.take 1 = [false] := by
  obtain ⟨u, hu⟩ := pump_exists_cons_cons_of_take_two h
  rw [hu]
  rfl

theorem pump_succ_eq {c a : Nat} {t : Word} (h : (t.drop c).take 1 = [false]) :
    pump (c + 1) a t = pump c a t := by
  obtain ⟨u, hu⟩ := pump_exists_cons_of_take_one h
  have hd : t.drop (c + 1) = u := by
    have e := List.drop_drop (i := 1) (j := c) (l := t)
    rw [hu] at e
    simpa using e.symm
  have htake : t.take (c + 1) = t.take c ++ [false] := by
    have hts := take_split (p := c) (q := c + 1) (Nat.le_succ c) t
    have e : c + 1 - c = 1 := by omega
    rw [e, hu] at hts
    simpa using hts
  simp only [pump, htake, hu, hd, List.append_assoc, pump_Z_append_cons,
    List.cons_append, List.nil_append]

theorem pump_ready_one_del {c : Nat} : ∀ {z : Word} {q : Nat},
    (z.drop c).take 2 = [false, false] → q < z.length →
    ((del q z).drop c).take 1 = [false] := by
  induction c with
  | zero =>
    intro z q hr hq
    simp only [List.drop_zero] at hr
    obtain ⟨u, hu⟩ := pump_exists_cons_cons_of_take_two hr
    rw [hu]
    cases q with
    | zero => simp [del]
    | succ q => simp [del]
  | succ c ih =>
    intro z q hr hq
    cases z with
    | nil => simp at hr
    | cons b t =>
      have hr' : (t.drop c).take 2 = [false, false] := by
        simpa [List.drop_succ_cons] using hr
      cases q with
      | zero =>
        obtain ⟨u, hu⟩ := pump_exists_cons_cons_of_take_two hr'
        have hd : t.drop (c + 1) = false :: u := by
          have e := List.drop_drop (i := 1) (j := c) (l := t)
          rw [hu] at e
          simpa using e.symm
        simp only [del]
        rw [hd]
        rfl
      | succ q =>
        have hq' : q < t.length := by
          simp only [List.length_cons] at hq; omega
        have hih := ih hr' hq'
        simpa [del, List.drop_succ_cons] using hih

theorem pump_del_forward {c a : Nat} : ∀ {w : Word} {p : Nat},
    (w.drop c).take 1 = [false] → p < w.length →
    pump c a (del p w) ∈ delBall (pump c a w) := by
  induction c with
  | zero =>
    intro w p hr hp
    have e1 : pump 0 a w = Z a ++ w := by simp [pump]
    have e2 : pump 0 a (del p w) = Z a ++ del p w := by simp [pump]
    refine List.mem_map.mpr ⟨p + a, List.mem_range.mpr ?_, ?_⟩
    · rw [pump_length]; omega
    · rw [e1, e2, Nat.add_comm p a]
      simpa [pump_Z_length] using pump_del_append_right (Z a) w p
  | succ c ih =>
    intro w p hr hp
    cases w with
    | nil => simp at hp
    | cons b t =>
      simp only [List.drop_succ_cons] at hr
      cases p with
      | zero =>
        refine List.mem_map.mpr ⟨0, List.mem_range.mpr ?_, ?_⟩
        · rw [pump_succ_cons]; simp
        · rw [pump_succ_cons]
          simp only [del]
          exact (pump_succ_eq hr).symm
      | succ p =>
        have hp' : p < t.length := by
          simp only [List.length_cons] at hp; omega
        have ihmem := ih hr hp'
        obtain ⟨q, hq, hqeq⟩ := List.mem_map.mp ihmem
        rw [List.mem_range] at hq
        refine List.mem_map.mpr ⟨q + 1, List.mem_range.mpr ?_, ?_⟩
        · rw [pump_succ_cons]
          simp only [List.length_cons]; omega
        · rw [pump_succ_cons]
          simp only [del]
          rw [pump_succ_cons, hqeq]

theorem pump_del_reverse {c a : Nat} : ∀ {z : Word} {p : Nat},
    (z.drop c).take 2 = [false, false] → p < (pump c a z).length →
    ∃ q, q < z.length ∧ pump c a (del q z) = del p (pump c a z) := by
  induction c with
  | zero =>
    intro z p hr hp
    simp only [List.drop_zero] at hr
    obtain ⟨u, hu⟩ := pump_exists_cons_cons_of_take_two hr
    subst hu
    have e1 : pump 0 a (false :: false :: u) = Z a ++ (false :: false :: u) := by
      simp [pump]
    have hp2 : p < a + (u.length + 2) := by
      rw [e1] at hp
      simpa [pump_Z_length] using hp
    by_cases hpa : p < a
    · refine ⟨0, by simp, ?_⟩
      have e2 : pump 0 a (del 0 (false :: false :: u)) = Z a ++ (false :: u) := by
        simp [pump, del]
      have hp' : p < (Z a).length := by rw [pump_Z_length]; exact hpa
      rw [e2, e1, pump_del_append_left hp', pump_del_Z hpa]
      obtain ⟨a', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show a ≠ 0 by omega)
      have hZa : Z (a' + 1) = Z a' ++ [false] := by
        rw [pump_Z_append_false]; simp [Z, List.replicate_succ]
      rw [hZa]
      simp [List.append_assoc]
    · refine ⟨p - a, by simp only [List.length_cons]; omega, ?_⟩
      have e2 : pump 0 a (del (p - a) (false :: false :: u)) =
          Z a ++ del (p - a) (false :: false :: u) := by simp [pump]
      rw [e2, e1, show p = a + (p - a) by omega]
      simpa [pump_Z_length] using
        (pump_del_append_right (Z a) (false :: false :: u) (p - a)).symm
  | succ c ih =>
    intro z p hr hp
    cases z with
    | nil => simp at hr
    | cons b t =>
      have hr' : (t.drop c).take 2 = [false, false] := by
        simpa [List.drop_succ_cons] using hr
      rw [pump_succ_cons] at hp
      cases p with
      | zero =>
        refine ⟨0, by simp, ?_⟩
        rw [pump_succ_cons]
        simp only [del]
        exact pump_succ_eq (pump_take_one_of_take_two hr')
      | succ p =>
        have hp' : p < (pump c a t).length := by
          simp only [List.length_cons] at hp; omega
        obtain ⟨q, hq, heq⟩ := ih hr' hp'
        refine ⟨q + 1, by simp only [List.length_cons]; omega, ?_⟩
        rw [pump_succ_cons]
        simp only [del]
        rw [pump_succ_cons, heq]

theorem transport {n c a : Nat} {z y : Word} (hc : c < n) (hr : Ready c z)
    (hy : Opt (n + a) (pump c a z) y) :
    ∃ x, Opt n z x ∧ y = pump c a x ∧
      ∀ u ∈ delBall x, pump c a u ∈ delBall y := by
  obtain ⟨hylen, hyw, hmem⟩ := hy
  obtain ⟨p, hp, hpeq⟩ := List.mem_map.mp hmem
  rw [List.mem_range] at hp
  have hlenV : (y ++ Z 7).length = n + a + 7 := by
    simp [pump_Z_length, hylen]
  have hdel_len := pump_length_del hp
  rw [hpeq, hlenV] at hdel_len
  have hzlen : z.length = n + 8 := by
    have h1 := pump_length c a z
    omega
  obtain ⟨q, hq, hqeq⟩ := pump_del_reverse hr hp
  have hvlen : (del q z).length = n + 7 := by
    have h1 := pump_length_del hq
    omega
  have hpumpv : pump c a (del q z) = y ++ Z 7 := hqeq.trans hpeq
  have hvmem : del q z ∈ delBall z :=
    List.mem_map.mpr ⟨q, List.mem_range.mpr hq, rfl⟩
  have hclen : c ≤ (del q z).length := by omega
  have hx_y : pump c a ((del q z).take n) = y := by
    calc pump c a ((del q z).take n) = (pump c a (del q z)).take (n + a) :=
          pump_take_pump (Nat.le_of_lt hc) hclen
      _ = (y ++ Z 7).take (n + a) := by rw [hpumpv]
      _ = y := by rw [← hylen]; exact List.take_left
  have hdrop : (del q z).drop n = Z 7 := by
    calc (del q z).drop n = (pump c a (del q z)).drop (n + a) :=
          (pump_drop_pump (Nat.le_of_lt hc) hclen).symm
      _ = (y ++ Z 7).drop (n + a) := by rw [hpumpv]
      _ = Z 7 := by rw [← hylen]; exact List.drop_left
  have hx_pad : (del q z).take n ++ Z 7 = del q z := by
    calc (del q z).take n ++ Z 7 = (del q z).take n ++ (del q z).drop n := by
          rw [hdrop]
      _ = del q z := List.take_append_drop n _
  have hxlen : ((del q z).take n).length = n := by
    rw [List.length_take]
    exact Nat.min_eq_left (by omega)
  have hxw : 2 ≤ weight ((del q z).take n) := by
    rw [← pump_weight, hx_y]; exact hyw
  have hxready : (((del q z).take n).drop c).take 1 = [false] := by
    have h1 := pump_ready_one_del hr hq
    calc (((del q z).take n).drop c).take 1 =
          (((del q z).drop c).take (n - c)).take 1 := by rw [List.drop_take]
      _ = ((del q z).drop c).take 1 := by
          rw [List.take_take, Nat.min_eq_left (show 1 ≤ n - c by omega)]
      _ = [false] := h1
  refine ⟨(del q z).take n, ⟨hxlen, hxw, by rw [hx_pad]; exact hvmem⟩,
    hx_y.symm, ?_⟩
  intro u hu
  obtain ⟨p2, hp2, hp2eq⟩ := List.mem_map.mp hu
  rw [List.mem_range] at hp2
  rw [← hp2eq, ← hx_y]
  exact pump_del_forward hxready hp2

#print axioms transport
end Packing
