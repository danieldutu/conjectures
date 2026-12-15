import Stages
namespace Packing.Scan

def startMap (b : Nat) := pump 8 b ∘ id
def move (a b : Nat) := pump 5 a ∘ pump 9 b ∘ pump 17 a ∘ id
def finish (a d : Nat) := pump 5 a ∘ pump (15+d) a ∘ id

theorem entryFit (b : Nat) : Fit entry (startMap b) (16+b) 0 8 0 := by
  have ok : baseCheck entry 0 8 [(8,1)] = true := by native_decide
  obtain ⟨ft,clear⟩ := base ok
  exact grow ft (clear 8 1 (by simp)) (by decide) b 0 8 0 (by omega)
    (Or.inl (by simp))

theorem moveFit (a b : Nat) : Fit step (move a b) (18+a+b+a) (8+a) (9+a) 0 := by
  have ok : baseCheck step 8 9 [(5,2),(9,1),(17,0)] = true := by native_decide
  obtain ⟨ft,clear⟩ := base ok
  have hn : step.n = 18 := rfl
  have first := grow ft (clear 17 0 (by simp)) (by omega) a 8 9 a (by omega)
    (Or.inl (by decide))
  have second := grow first (earlier ft (clear 9 1 (by simp)) (by decide : 9+2 ≤ 17) (by omega) a)
    (by omega) b 8 9 a (by omega) (Or.inl (by decide))
  have ready := earlier ft (clear 5 2 (by simp)) (by decide : 5+2 ≤ 17) (by omega) a
  exact grow second (earlier first ready (by decide : 5+2 ≤ 9) (by omega) b)
    (by omega) a (8+a) (9+a) 0 (by omega) (Or.inr (by simp))

def lastCase (d : Nat) := if d = 0 then even else odd

theorem endFit (a d : Nat) (hd : d ≤ 1) :
    Fit (lastCase d) (finish a d) (16+d+a+a) (8+a) (13+a) 0 := by
  have ok : baseCheck (lastCase d) 8 13 [(5,2),(15+d,0)] = true ∧
      (lastCase d).n = 16+d := by
    rcases (show d = 0 ∨ d = 1 by omega) with rfl|rfl <;> native_decide
  obtain ⟨test,hn⟩ := ok
  obtain ⟨ft,clear⟩ := base test
  have first := grow ft (clear (15+d) 0 (by simp)) (by omega) a 8 13 a (by omega)
    (Or.inl (by omega))
  have ready := earlier ft (clear 5 2 (by simp)) (by omega : 5+2 ≤ 15+d) (by omega) a
  rw [← hn]
  exact grow first ready (by omega) a (8+a) (13+a) 0 (by omega) (Or.inr (by simp))

end Packing.Scan
