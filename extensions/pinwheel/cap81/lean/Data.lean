import Cover
namespace Pinwheel

def atlas : Atlas where
  tree := (include_str "tree.txt").toUTF8
  word := readCycle (include_str "words.txt").toUTF8 (include_str "cycles.txt").toUTF8
  neg := readBlock (include_str "blocks.txt").toUTF8 (include_str "rows.txt").toUTF8
  nw := 408
  nn := 380

theorem cycles : every atlas.nw (fun k => checkCycle (atlas.word k)) = true := by native_decide
theorem tree : visit atlas 120 0 (fun _ => 1) (fun _ => 81) = true := by native_decide
theorem special : jobs (fun i => decide ((atlas.word 0).d i = boundary 81 i ∧
    (atlas.neg 379).q i = boundary 80 i)) = true := by native_decide
theorem ranks : every atlas.nn (fun k => checkBlock (atlas.neg k)) = true := by native_decide
