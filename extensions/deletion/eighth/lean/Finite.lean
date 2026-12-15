import Construction
import Packing
import Groups
namespace Packing
abbrev Word := List Bool

def mask (ys : List Word) : List Word → Nat
 | [] => 0
 | z::zs => (mask ys zs <<< 1) ||| (if z ∈ ys then 1 else 0)

theorem disjoint {a b : List Word} (h : ∀ z ∈ a, z ∉ b) (ds : List Word) :
    free (mask a ds) (mask b ds) := by
  unfold free
  induction ds with
  | nil => simp [mask]
  | cons z zs ih =>
    apply Nat.eq_of_testBit_eq
    intro i
    cases i with
    | zero =>
      by_cases e : z ∈ a
      · simp [mask,e,h z e]
      · simp [mask,e]
    | succ i =>
      have t := congrArg (fun x : Nat => x.testBit i) ih
      simp only [Nat.testBit_and, Nat.zero_testBit] at t
      simp only [mask,Nat.testBit_and,Nat.testBit_or]
      have one : Nat.testBit 1 (i+1) = false := by rw [Nat.testBit_succ]; simp
      split <;> split <;> simpa only [one,Nat.testBit_shiftLeft, Nat.zero_testBit, Nat.succ_sub_one, Bool.or_false, decide_true, Nat.le_add_left, Bool.true_and] using t

theorem addGroups (ls gs : Groups) (k : Nat)
    (bound : ∀ xs, Covers gs xs → xs.Pairwise free → xs.length ≤ k)
    (h : Cliques (ls++gs)) (xs : List Nat) (cv : Covers (ls++gs) xs) (hw : xs.Pairwise free) :
    xs.length ≤ k + ls.length := by
  induction ls generalizing xs with
  | nil => exact bound xs cv hw
  | cons g ls ih =>
    have hh : Cliques (ls++gs) := fun l hl => h l (List.mem_cons_of_mem _ hl)
    by_cases active : ∃ x ∈ xs, x ∈ g
    · obtain ⟨x,hx,gx⟩ := active
      obtain ⟨ys,hy,cy,e⟩ := take (h g (by simp)) hw (gs := ls++gs) cv hx gx
      have cy' : Covers (ls++gs) ys := by
        intro y ey
        obtain ⟨l,hl,e⟩ := cy y ey
        obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hl
        exact ⟨a,ha,(List.mem_filter.mp e).1⟩
      have := ih hh ys cy' hy
      simp; omega
    · have := ih hh xs (skip (gs := ls++gs) cv active) hw
      simp; omega

def raw (n : Nat) := (hints[n-7]!).map fun l =>
  l.map fun x => (List.range n).map (fun i => x.testBit i)

def dict (n : Nat) := ((raw n).flatten.flatMap delBall).eraseDups
def val (n : Nat) (w : Word) := mask (delBall w) (dict n)
def groups (n : Nat) : Groups :=
  let ds := dict n
  (raw n).map (fun g => g.map (fun x => mask (delBall x) ds))

def cut (n : Nat) := #[19,24,28,34,38,44,48,54,58][n-7]!
def limit (n : Nat) := #[13,18,24,32,40,50,62,75,90][n-7]!

def test (n : Nat) :=
  let gs := groups n
  let m := cut n
  let k := limit n
  let small := gs.take m
  let rest := gs.drop m
  (wordsOfLen n).all (fun w => decide (wsum w ≤ n+8 → w ∈ (raw n).flatten)) &&
  gs.all (fun g => g.all (fun x => g.all (fun y => x &&& y != 0))) &&
  decide (rest.length ≤ k) && search m (k-rest.length) small


theorem dataOK : ((List.range 9).all fun i => test (7+i)) = true := by native_decide
end Packing
