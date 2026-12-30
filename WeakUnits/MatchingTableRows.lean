module
public import WeakUnits.ProductsAlongColumns

@[expose] public section

/-! # The row criterion for pulling a two-dimensional label -/
namespace WeakUnits.Cells.Plane.Tiling
open Native
open Theta Theta.Site Theta.Strings Theta.Positive Theta.Collapse Theta.Collapse.Wreath
open Band Panel
variable {O : Type} {U : Layer (objects O).next} {G : U.Ends → Type}
    {x y z : Tile G} {l m n k : Nat} {X Y : Profile 2} {P Q : Profile 1}
noncomputable section

open Native.String
variable {p : Alphabet.Word (FreeSource.two G)}

theorem grouped_row (b : Picture p) (f : Grouping (sizeOfShape X) (sizeOfShape b.shape))
    (i : Fin X.outer.len) (k : Fin (X.slot i).outer.len) :
    SumTo (f.outer.map.atV i.val (Nat.le_of_lt i.isLt))
      (f.outer.map.atV (i.val+1) i.isLt) (Grouping.block (read b) f i k)
      (f.outer.map.atV (i.val+1) i.isLt) (boxes (row (Tiling.pull f b.label) i) k) := by
  let e := picked (W := site 1) (arrow f) (positive f) i
  refine sum_entries (P := X.slot i) b.label (f.outer.map.bound _ i.isLt) e k
    _ ?_ (f.outer.strict.step i) (Nat.le_refl _)
  intro j s t
  let r : Fin b.shape.outer.len := ⟨j,Nat.lt_of_lt_of_le t (f.outer.map.bound _ i.isLt)⟩
  let v := f.inner i r ⟨s,t⟩
  let a := coarsen (P := b.shape.slot r) (X := (X.slot i).shape)
    v.map v.strict (row b.label r)
  exact (portion_one a k.isLt).symm.trans (read_coarsen (P := b.shape.slot r) (Q := X.slot i)
    v.map v.strict (row b.label r) (Nat.lt_succ_self k.val) k.isLt)

theorem matches_iff (a b : Picture p) (f : Grouping (read a).layout (read b).layout) :
    Grouping.Matches (read a) (read b) f ↔ Tiling.pull (X := a.shape) f b.label = a.label := by
  change Grouping (sizeOfShape a.shape) (sizeOfShape b.shape) at f
  constructor
  · intro h
    apply Band.ext (N := vertical G) a.shape.positive
    intro i
    apply Band.ext (N := last G) (a.shape.slot i).positive
    intro k
    have r : SumTo _ _ (Grouping.block (read b) f i k)
        (f.outer.map.atV (i.val+1) i.isLt) (boxes (row a.label i) k) := by
      erw [← vertical_at (P := a.shape.slot i) (row a.label i) k]
      exact h i k
    exact (grouped_row b f i k).unique r
  intro h i k
  have e := grouped_row b f i k
  rw [h] at e
  exact (vertical_at (P := a.shape.slot i) (row a.label i) k).symm ▸ e

end
end WeakUnits.Cells.Plane.Tiling
