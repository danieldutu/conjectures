import ScanData
namespace Packing.Scan

abbrev State := Nat × Nat
abbrev Rows := List (Word × Nat)

def unpack : List Word → Nat → List Word
  | [], _ => []
  | w::ws, u =>
    let rest := unpack ws (u >>> 1)
    if u.testBit 0 then w::rest else rest

def options (n : Nat) (ds : List Word) (z : Word) : List Nat :=
  ((delBall z).eraseDups.filterMap fun v =>
    let x := v.take n
    if 2 ≤ weight x ∧ v = x ++ List.replicate 7 false then
      some (mask (delBall x) ds)
    else none).eraseDups

def advance (opts : List Nat) (keep : Nat) (s : State) : List State :=
  let takeOne := opts.filterMap fun b =>
    if s.2 &&& b = 0 then some (s.1, (s.2 ||| b) &&& keep) else none
  if s.1 < 7 then (s.1+1,s.2 &&& keep)::takeOne else takeOne

local instance : Hashable State := ⟨fun s => hash (s.2 % 1000000007 + s.1*1000000007)⟩

def dedup (xs : List State) : List State :=
  (Std.HashSet.ofList xs).toList

def run (n : Nat) (ds : List Word) : Rows → List State → List State
  | [], xs => xs
  | (z,k)::zs, xs =>
    let os := options n ds z
    run n ds zs (dedup (xs.flatMap (advance os k)))

def Case.dict (a : Case) := a.after ++ a.extra
def Case.init (a : Case) (s : State) : State :=
  (s.1,mask (unpack a.before s.2) a.dict)

def covers (goal : List State) (s : State) :=
  goal.any fun t => decide (t.1 ≤ s.1 ∧ t.2 &&& s.2 = t.2)

def testScan (a : Case) (start goal : List State) :=
  (run a.n a.dict a.rows (start.map a.init)).all (covers goal)

end Packing.Scan
