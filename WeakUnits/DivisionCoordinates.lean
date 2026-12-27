module
public import WeakUnits.CoarseningCuts

@[expose] public section

/-! # Encoding each labelled division by its prefix areas and all interval products -/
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

namespace Division
variable (d : Division x)

abbrev drawn (i : Nat) := Shows i d.labels
abbrev idx (i) (h : i ≤ d.shape.outer.len) := level d.labels i h

theorem bottom : d.idx 0 (Nat.zero_le _) = 0 := rfl

theorem top : d.idx _ (Nat.le_refl _) = area x :=
  (end_level (P := d.shape) d.labels).trans (congrArg area d.value)

theorem hit (i h) : d.drawn (d.idx i h) := ⟨i,h,rfl⟩

theorem index_bound {i} (a : d.drawn i) : i ≤ area x := by
  obtain ⟨j,h,e⟩ := a
  apply Nat.le_of_not_gt
  intro u
  exact Nat.not_lt_of_ge h (reflect_level d.labels (Nat.lt_of_le_of_lt (Nat.le_of_eq d.top) (Nat.lt_of_lt_of_eq u e.symm)))

open Classical in
def interval (i j : Nat) : Stage G :=
  if v : d.drawn i ∧ d.drawn j ∧ i < j then
    cell (portion d.labels
      (reflect_level d.labels (Nat.lt_of_le_of_lt (Nat.le_of_eq v.1.choose_spec.choose_spec)
        (Nat.lt_of_lt_of_eq v.2.2 v.2.1.choose_spec.choose_spec.symm))) v.2.1.choose_spec.choose)
  else blank

theorem piece (h : i < j) (k : j ≤ d.shape.outer.len) :
    d.interval (d.idx i (Nat.le_trans (Nat.le_of_lt h) k)) (d.idx j k) =
      cell (portion d.labels h k) := by
  have p := d.hit i (Nat.le_trans (Nat.le_of_lt h) k)
  have q := d.hit j k
  have s : d.idx i (Nat.le_trans (Nat.le_of_lt h) k) < d.idx j k := level_strict d.labels h
  rw [interval,dite_eq_left ⟨p,q,s⟩]
  have a := level_injective _ p.choose_spec.choose_spec
  have b := level_injective _ q.choose_spec.choose_spec
  exact congrArg cell (by congr 1)

theorem together (h : i < j) (l : j < k) (w : k ≤ d.shape.outer.len) :
    mul (d.interval (d.idx i (by omega)) (d.idx j (by omega)))
      (d.interval (d.idx j (by omega)) (d.idx k w)) =
      d.interval (d.idx i (by omega)) (d.idx k w) := by
  rw [d.piece h, d.piece l, d.piece (Nat.lt_trans h l)]
  exact Stage.down (portion_split d.labels h l w)

end Division

end Panel

end
end WeakUnits.Cells.Plane
