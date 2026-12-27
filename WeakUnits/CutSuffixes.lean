module
public import WeakUnits.SlidingCuts

@[expose] public section

/-! # Moving intervals and composing them along a flag -/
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

variable {f : Subst G K}

namespace CutChain
variable {a b c : CutChain x n}
variable (a : CutChain x n) (s : Slide f x)

def rest (i : Nat) := a.part i n

theorem tail (p : a.mark i) : Suffix x (a.rest i) :=
  ⟨a.part 0 i,(a.glue a.first p a.last (Nat.zero_le _) (a.bound p)).trans a.full⟩

theorem before (p : a.mark i) (q : a.mark j) (h : i ≤ j) :
    mul (a.part i j) (a.rest j) = a.rest i :=
  a.glue p q a.last h (a.bound q)

theorem whole_tail (p : a.mark i) (q : a.mark j) (h : i ≤ j) :
    Suffix x (mul (a.part i j) (a.rest j)) := by
  rw [a.before p q h]
  exact a.tail p

theorem good (p : a.mark i) (q : a.mark j) (h : i ≤ j) : a.part i j ≠ failed := by
  intro h'
  have t := (a.whole_tail p q h).good
  rw [h'] at t
  exact t rfl

def shifted (i : Nat) := s.head (a.rest i) ≠ blank
def old (i j : Nat) := mapped f (a.part i j)
def cross (i j : Nat) := mul (a.old (f := f) i j) (s.head (a.rest j))
def moved (i j : Nat) := s.move (a.part i j) (a.rest j)

theorem starts : a.shifted s 0 := by
  rw [shifted,rest,a.full]
  exact s.start

theorem stops : ¬ a.shifted s n := by
  rw [shifted,rest,a.same a.last,s.last]
  exact fun h => h rfl

theorem fixed (p : a.mark i) (q : a.mark j) (h : i ≤ j) (t : ¬ a.shifted s i) :
    ¬ a.shifted s j ∧ a.moved s i j = a.old (f := f) i j := by
  have e := Classical.byContradiction t
  have d := s.fixed _ _ (a.whole_tail p q h) (by rw [a.before p q h]; exact e)
  exact ⟨fun k => k d.1,d.2⟩

theorem old_old (f : Subst G K) (p : a.mark i) (q : a.mark j) (u : a.mark k)
    (h : i ≤ j) (v : j ≤ k) :
    mul (a.old (f := f) i j) (a.old (f := f) j k) = a.old (f := f) i k := by
  have d := a.glue p q u h v
  exact (mapped_mul f (d.symm ▸ a.good p u (Nat.le_trans h v))).trans (congrArg _ d)

theorem old_cross (p : a.mark i) (q : a.mark j) (u : a.mark k) (h : i ≤ j) (v : j ≤ k) :
    mul (a.old (f := f) i j) (a.cross s j k) = a.cross s i k := by
  rw [cross,cross,← Stage.assoc,a.old_old f p q u h v]

theorem cross_moved (p : a.mark i) (q : a.mark j) (u : a.mark k) (h : i ≤ j) (v : j ≤ k) :
    mul (a.cross s i j) (a.moved s j k) = a.cross s i k := by
  have d := s.square _ _ (a.whole_tail q u v)
  rw [a.before q u v] at d
  rw [cross,moved,Stage.assoc,← d]
  exact a.old_cross s p q u h v

theorem moved_moved (p : a.mark i) (q : a.mark j) (u : a.mark k) (h : i ≤ j) (v : j ≤ k) :
    mul (a.moved s i j) (a.moved s j k) = a.moved s i k := by
  have d := s.seq (a.part i j) (a.part j k) (a.rest k) (by
    rw [a.before q u v]
    exact a.whole_tail p q h)
  rw [a.before q u v,a.glue p q u h v] at d
  exact d

end CutChain

end Panel

end
end WeakUnits.Cells.Plane
