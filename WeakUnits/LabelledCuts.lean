module
public import WeakUnits.SubstituteStrip

@[expose] public section

/-! # Finite strings of cuts decorated by genuine labelled interval products -/
namespace WeakUnits.Cells.Plane
open Native
variable {B O : Type} {d : Nat} {S : Signature B d} {A : Layer S}
    {U : Layer (objects O).next} {V : Layer U.next}
noncomputable section

open Theta Theta.Site Theta.Strings Theta.Positive Theta.Collapse Theta.Collapse.Wreath
open Pasting (Arrow)
open Band
namespace Panel
open Stage Interval
variable {G K : U.Ends → Type} {x y z : Tile G} {n k i j l m r : Nat}

/-- The indices of the marks may have gaps. Every nonempty interval
    carries a genuine term, and every interior mark is removable. -/
structure CutChain (x : Tile G) (n : Nat) where
  mark : Nat → Prop
  first : mark 0
  last : mark n
  bound : ∀ {i}, mark i → i ≤ n
  middle : ∃ i, mark i ∧ 0 < i ∧ i < n
  part : Nat → Nat → Stage G
  same : ∀ {i}, mark i → part i i = blank
  full : part 0 n = cell x
  term : ∀ {i j}, mark i → mark j → i < j → ∃ a, part i j = cell a
  glue : ∀ {i j k}, mark i → mark j → mark k → i ≤ j → j ≤ k →
    mul (part i j) (part j k) = part i k

namespace CutChain
variable {a b c : CutChain x n}

structure Includes (a b : CutChain x n) : Prop where
  mark : ∀ {i}, a.mark i → b.mark i
  agree : ∀ {i j}, a.mark i → a.mark j → i < j → a.part i j = b.part i j

theorem pos (a : CutChain x n) : 0 < n := by
  obtain ⟨_,_,h,r⟩ := a.middle
  exact Nat.lt_trans h r

variable (a : CutChain x n)

structure Listing (a : CutChain x n) where
  size : Nat
  index : Arrow size n
  inc : Increasing index
  all : ∀ i, Runs.Occurs index i ↔ a.mark i

def list : Listing a := by
  let e := Runs.enumerate n a.mark ⟨_,a.first⟩ (fun _ => a.bound)
  exact ⟨e.choose,e.choose_spec.choose,e.choose_spec.choose_spec.1,e.choose_spec.choose_spec.2⟩

namespace Listing
variable {a} (s : Listing a)

theorem marked (i hi) : a.mark (s.index.atV i hi) :=
  (s.all _).mp (Runs.occurs s.index i hi)

theorem active : Support.Ordinal.Active s.index := by
  have l := (Runs.bounds ((s.all _).mpr a.first)).1
  have r := (Runs.bounds ((s.all _).mpr a.last)).2
  exact ⟨Nat.eq_zero_of_le_zero l,Nat.le_antisymm s.index.last_le r⟩

theorem long : 1 < s.size := by
  obtain ⟨t,h,l,r⟩ := a.middle
  obtain ⟨i,w,v⟩ := (s.all _).mpr h
  have u : i ≠ 0 := by
    rintro rfl
    exact Nat.ne_of_gt l (v.symm.trans s.active.1)
  have b : i ≠ s.size := by
    rintro rfl
    exact Nat.ne_of_lt r (v.symm.trans s.active.2)
  omega

abbrev shape := (Profile.disk 0).copies s.size (Nat.lt_trans Nat.zero_lt_one s.long)

end Listing

end CutChain

end Panel

end
end WeakUnits.Cells.Plane
