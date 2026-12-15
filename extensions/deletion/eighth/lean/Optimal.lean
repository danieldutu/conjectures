import Boundary
import Replay
namespace Packing.Scan

/-- Only the image of the dictionary matters when changing coordinates. -/
theorem unpackMap (ds : List Word) (φ : Word → Word) (u : Nat) :
    unpack (ds.map φ) u = (unpack ds u).map φ := by
  induction ds generalizing u with
  | nil => rfl
  | cons w ws ih =>
    rw [List.map_cons,unpack,unpack,ih]
    split <;> rfl

theorem reindex {f : Choice} {L ds bs : List Word} {φ : Word → Word}
    {s : State} (e : ds.map φ = bs) :
    Tracks f L φ ds s ↔ Tracks f L id bs s := by
  subst bs
  simp [Tracks,unpackMap]

def Budget (n : Nat) (f : Choice) :=
  ∀ L : List Word, L.Nodup → (∀ z ∈ L, Good n z) → misses f L ≤ 7

def Past (n i : Nat) (L : List Word) :=
  L.Nodup ∧ ∀ z ∈ L, Good n z ∧ weight (z.drop i) ≤ 1

theorem extendPast {n i j : Nat} {L : List Word} {a : Case} {φ : Word → Word}
    (past : Past n i L) (ft : Fit a φ n i j 0) (ij : i ≤ j) :
    Past n j (L ++ names φ a.rows) := by
  constructor
  · refine List.nodup_append.mpr ⟨past.1,ft.nd,?_⟩
    intro z hz t ht eq
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp ht
    have le := (past.2 z hz).2
    rw [eq] at le
    have := (ft.part r hr).lo
    omega
  intro z hz
  rcases List.mem_append.mp hz with old|new
  · obtain ⟨good,le⟩ := past.2 z old
    refine ⟨good,?_⟩
    have e := weight_append ((z.drop i).take (j-i)) ((z.drop i).drop (j-i))
    rw [List.take_append_drop,List.drop_drop,Nat.add_sub_of_le ij] at e
    omega
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp new
  have p := ft.part r hr
  exact ⟨p.good,p.hi⟩

def ReadyAt (n i : Nat) (f : Choice) (ds : List Word) (states : List State) :=
  ∃ L, Past n i L ∧ ∃ s ∈ states, Tracks f L id ds s

theorem cross {n i j : Nat} {f : Choice} {a : Case} {φ : Word → Word}
    {input output : List Word} {start goal : List State}
    (sel : Sel n f) (budget : Budget n f) (ft : Fit a φ n i j 0) (ij : i ≤ j)
    (test : testScan a start goal = true)
    (before : a.before.map φ = input) (after : a.after.map φ = output)
    (ini : ReadyAt n i f input start) : ReadyAt n j f output goal := by
  obtain ⟨L,past,s,hs,tracks⟩ := ini
  have next := extendPast past ft ij
  have ad : ∀ r ∈ a.rows, Admits a.n φ f r.1 := by
    intro r hr y hy
    obtain ⟨x,⟨len,hw,hx⟩,lift⟩ := ft.back r hr y (sel.1 _ _ hy)
    exact ⟨x,len,hw,hx,lift⟩
  have bd := budget _ next.1 (fun z hz => (next.2 z hz).1)
  obtain ⟨t,ht,tr⟩ := pass test sel.2 next.1 ad bd ⟨s,hs,(reindex before).mpr tracks⟩
  exact ⟨_,next,t,ht,(reindex after).mp tr⟩

/-- At cut 8+a the gap between the two variable regions has size b. -/
theorem reach (a b n : Nat) (eq : n = 16+a+b+a) {f : Choice}
    (sel : Sel n f) (budget : Budget n f) : ReadyAt n (8+a) f (boundary a b) cert := by
  induction a generalizing b with
  | zero =>
    have ft := entryFit b
    rw [show 16+b = n by omega] at ft
    apply cross sel budget ft (by decide) enterOK (input:=[]) (by rfl) (startEq b)
    exact ⟨[],by simp [Past],(0,0),by simp,by simp [Tracks,unpack]⟩
  | succ a ih =>
    have ft := moveFit a b
    rw [show 18+a+b+a = n by omega] at ft
    rw [show 8+(a+1) = 9+a by omega]
    exact cross sel budget ft (by omega) stepOK (moveIn a b) (moveOut a b)
      (ih (b+2) (by omega))

theorem exclude {n : Nat} (hn : 16 ≤ n) {f : Choice} (sel : Sel n f)
    (budget : Budget n f) : False := by
  let a := (n-16)/2
  let d := (n-16)%2
  have hd : d ≤ 1 := by unfold d; omega
  have eq : n = 16+a+d+a := by unfold a d; omega
  have ft := endFit a d hd
  rw [show 16+d+a+a = n by omega] at ft
  have endOK : testScan (lastCase d) cert [] = true := by
    unfold lastCase
    split
    · exact evenOK
    exact oddOK
  obtain ⟨_,_,_,h,_⟩ := cross sel budget ft (by omega) endOK (finishIn a d hd) rfl
    (reach a d n eq sel budget)
  contradiction

end Packing.Scan
namespace Packing

theorem upperSharp (n : Nat) (hn : 7 ≤ n) (C : List Word) (h : Legal n C) :
    C.length ≤ q (n+8) - 14 := by
  by_cases small : n ≤ 15
  · obtain ⟨D,_,e,mx⟩ := exactFinite n hn small
    rw [← e]
    exact mx C h
  have bound : C.length + 14 ≤ q (n+8) := by
    apply Nat.le_of_not_gt
    intro big
    obtain ⟨f,sel,bd⟩ := selection hn C h big
    exact Scan.exclude (by omega) sel bd
  omega

/-- Exact optimum for all binary single-deletion codes at the eighth cutoff. -/
theorem optimal (n : Nat) (hn : 7 ≤ n) :
    Legal n (code n) ∧ (code n).length = q (n+8) - 14 ∧
    ∀ C, Legal n C → C.length ≤ (code n).length := by
  obtain ⟨h,e⟩ := construction n hn
  exact ⟨h,e,fun C hc => by rw [e]; exact upperSharp n hn C hc⟩

/-- Addition form makes the fourteen-word deficit explicit even over Nat. -/
theorem exactDeficit (n : Nat) (hn : 7 ≤ n) :
    Legal n (code n) ∧ (code n).length + 14 = q (n+8) ∧
    ∀ C, Legal n C → C.length + 14 ≤ q (n+8) := by
  obtain ⟨h,e,mx⟩ := optimal n hn
  have pos : 0 < (code n).length := by simp [code]
  refine ⟨h,by omega,?_⟩
  intro C hc
  have := mx C hc
  omega

#print axioms optimal
#print axioms exactDeficit
end Packing
