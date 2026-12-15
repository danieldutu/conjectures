import Cases
namespace Packing.Scan

/-- Boundary names have three fixed blocks of lengths 5, 3 and 7. -/
def token (a b : Nat) (w : Word) :=
  w.take 5 ++ (Z a ++ ((w.drop 5).take 3 ++ (Z b ++ (w.drop 8 ++ Z a))))

def boundary (a b : Nat) := entry.after.map (token a b)

theorem sizes : entry.after.all (fun w => decide (w.length = 15)) = true := by native_decide

theorem joinZ (a b : Nat) : Z a ++ Z b = Z (a+b) := by
  simp [Z]

theorem startEq (b : Nat) : entry.after.map (startMap b) = boundary 0 b := by
  apply List.map_congr_left
  intro w hw
  have cut : w.take 5 ++ (w.drop 5).take 3 = w.take 8 := by
    have e := List.take_append_drop 5 (w.take 8)
    rw [List.take_take] at e
    rw [List.take_drop]
    exact e
  simp only [token,startMap,Function.comp_apply,id_eq,show Z 0 = [] by rfl,
    List.nil_append,List.append_nil,pump,List.append_assoc]
  rw [← cut,List.append_assoc]

theorem moveIn (a b : Nat) : step.before.map (move a b) = boundary a (b+2) := by
  rw [show step.before = boundary 0 2 by native_decide,boundary,boundary,List.map_map]
  apply List.map_congr_left
  intro w hw
  have len := of_decide_eq_true (List.all_eq_true.mp sizes w hw)
  let A := w.take 5
  let B := (w.drop 5).take 3
  let C := w.drop 8
  have la : A.length = 5 := by simp [A,len]
  have lb : B.length = 3 := by simp [B,len]
  have lc : C.length = 7 := by simp [C,len]
  change pump 5 a (pump 9 b (pump 17 a (A ++ (Z 0 ++ (B ++ (Z 2 ++ (C ++ Z 0))))))) =
    A ++ (Z a ++ (B ++ (Z (b+2) ++ (C ++ Z a))))
  have e : pump 17 a (A ++ (Z 0 ++ (B ++ (Z 2 ++ (C ++ Z 0))))) =
      (A ++ B ++ Z 1) ++ (Z 1 ++ (C ++ Z a)) := by
    have le : (A ++ B ++ Z 2 ++ C).length = 17 := by simp [la,lb,lc,pump_Z_length]
    have t := splice (ys:=[]) le a
    simp only [List.append_nil,List.append_assoc] at t
    simpa only [show Z 0 = [] by rfl,List.nil_append,List.append_nil,List.append_assoc,
      show Z 2 = Z 1 ++ Z 1 by rfl] using t
  rw [e,splice (by simp [la,lb,pump_Z_length]),List.append_assoc,List.append_assoc,splice la]
  rw [← List.append_assoc (Z 1) (Z b),joinZ,← List.append_assoc (Z (1+b)) (Z 1),joinZ,
    show 1+b+1=b+2 by omega]

theorem moveOut (a b : Nat) : step.after.map (move a b) = boundary (a+1) b := by
  rw [show step.after = boundary 1 0 by native_decide,boundary,boundary,List.map_map]
  apply List.map_congr_left
  intro w hw
  have len := of_decide_eq_true (List.all_eq_true.mp sizes w hw)
  let A := w.take 5
  let B := (w.drop 5).take 3
  let C := w.drop 8
  have la : A.length = 5 := by simp [A,len]
  have lb : B.length = 3 := by simp [B,len]
  have lc : C.length = 7 := by simp [C,len]
  change pump 5 a (pump 9 b (pump 17 a (A ++ (Z 1 ++ (B ++ (Z 0 ++ (C ++ Z 1))))))) =
    A ++ (Z (a+1) ++ (B ++ (Z b ++ (C ++ Z (a+1)))))
  have le : (A ++ Z 1 ++ B ++ C ++ Z 1).length = 17 := by simp [la,lb,lc,pump_Z_length]
  have t := splice (ys:=[]) le a
  simp only [List.append_nil,List.append_assoc] at t
  simp only [show Z 0 = [] by rfl,List.nil_append,t]
  rw [← List.append_assoc A,← List.append_assoc _ B,splice (by simp [la,lb,pump_Z_length]),
    List.append_assoc,List.append_assoc,splice la]
  simp only [← List.append_assoc,joinZ]
  simp [List.append_assoc,← joinZ,Nat.add_comm]

theorem finishIn (a d : Nat) (hd : d ≤ 1) :
    (lastCase d).before.map (finish a d) = boundary a d := by
  have e : (lastCase d).before = boundary 0 d := by
    rcases (show d = 0 ∨ d = 1 by omega) with rfl|rfl <;> native_decide
  rw [e,boundary,boundary,List.map_map]
  apply List.map_congr_left
  intro w hw
  have len := of_decide_eq_true (List.all_eq_true.mp sizes w hw)
  have le : (token 0 d w).length = 15+d := by simp [token,len,pump_Z_length]; omega
  have t := splice (ys:=[]) le a
  simp only [List.append_nil] at t
  simp only [finish,Function.comp_apply,id_eq,t]
  simp only [token,show Z 0 = [] by rfl,
    List.nil_append,List.append_nil,List.append_assoc]
  rw [splice (by simp [len])]

end Packing.Scan
