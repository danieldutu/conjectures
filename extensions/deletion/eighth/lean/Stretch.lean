import Pump
import Selection
import Trace
namespace Packing.Scan

theorem splice {xs ys : Word} {c : Nat} (h : xs.length = c) (a : Nat) :
    pump c a (xs ++ ys) = xs ++ (Z a ++ ys) := by
  subst c
  simp [pump]

theorem restore {c a : Nat} {w : Word} (h : c ≤ w.length) :
    (pump c a w).take c ++ (pump c a w).drop (c+a) = w := by
  have hc : (w.take c).length = c := by simp [Nat.min_eq_left h]
  have e : pump c a w = w.take c ++ (Z a ++ w.drop c) := by simp [pump]
  rw [e,List.take_append_of_le_length (by omega),List.take_take,Nat.min_self,
    List.drop_append,hc,Nat.add_sub_cancel_left,List.drop_eq_nil_of_le (by omega)]
  simp [Z]

theorem sumP {c a : Nat} {w : Word} :
    wsum (pump c a w) = wsum w + a * weight (w.drop c) := by
  have h := wsum_append (w.take c) (w.drop c)
  rw [List.take_append_drop] at h
  simp only [pump,Z,wsum_append,wsum_replicate_false,weight_replicate_false,
    Nat.mul_zero,Nat.add_zero,List.length_append,List.length_replicate,Nat.add_mul]
  omega

theorem takeP {c a i : Nat} {w : Word} (h : i ≤ c) (hc : c ≤ w.length) :
    (pump c a w).take i = w.take i := by
  rw [pump,List.take_append_of_le_length (by simp; omega),
    List.take_append_of_le_length (by simp; omega),List.take_take,Nat.min_eq_left h]

theorem leftWt {c a i : Nat} {w : Word} (h : i ≤ c) (hc : c ≤ w.length) :
    weight ((pump c a w).drop i) = weight (w.drop i) := by
  have h1 := weight_append ((pump c a w).take i) ((pump c a w).drop i)
  have h2 := weight_append (w.take i) (w.drop i)
  rw [List.take_append_drop,pump_weight,takeP h hc] at h1
  rw [List.take_append_drop] at h2
  omega

theorem rightWt {c a i : Nat} {w : Word} (h : c ≤ i) (hc : c ≤ w.length) :
    weight ((pump c a w).drop (i+a)) = weight (w.drop i) := by
  rw [pump_drop_pump h hc]

end Packing.Scan
