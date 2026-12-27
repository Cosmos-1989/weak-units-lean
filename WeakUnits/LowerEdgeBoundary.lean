module
public import WeakUnits.EquivalenceEndpoints

@[expose] public section

/-! # Fixed two-dimensional boundaries in a three-dimensional target -/
namespace WeakUnits.Theta.Positive.PureSite
open Site Strings Collapse Rect
open Pasting (Arrow Simp Map TrivialFibration KanObject HEquiv)
noncomputable section
variable {n : Nat} {x y z : (theta n).Obj}


namespace Fold
namespace Top
open Collapse.Wreath
open Pasting (Over KanFibration)

variable (Y : Pre (siteCat 3))
abbrev three : Disks.Pair 3 := Disks.pair 3 2
abbrev two : Disks.Pair 2 := Disks.pair 2 1
abbrev short : Disks.Pair 3 := Disks.pair 3 1
abbrev lowerEdge := evaluate (Lower.restrict Y) ((bound 2).sk (peak 2))

theorem lifted_face (i) :
    (Reduction.top 2).i.map (two.faces.face i) = short.faces.face i := by
  change up ((Reduction.top 1).i.map ((Disks.pair 1 0).faces.face i)) =
    up ((Disks.pair 2 0).faces.face i)
  exact congrArg up (by cases i <;> exact point_one rfl)

theorem sides_agree {m} (t : (Y.obj (small three)).obj m) (i) :
    ((Lower.restrict Y).act (face two i)).app t = (Y.act (face short i)).app t :=
  congrArg (fun f : (siteCat 3).hom (small short) (large short) => (Y.act f).app t)
    (Subtype.ext (lifted_face i))

theorem same : SameBoundary three (Y := Y) (lowerEdge Y) := by
  intro m x y
  unfold lowerEdge
  rw [top_boundary]
  constructor
  · intro v
    apply detect short
    intro i
    exact (sides_agree Y x i).symm.trans
      ((Site.Label.at_eq v _ (side two i)).trans (sides_agree Y y i))
  intro v
  apply detect two
  intro i
  exact (sides_agree Y x i).trans
    ((Site.Label.at_eq v _ (side short i)).trans (sides_agree Y y i).symm)

end Top

end Fold

end
end WeakUnits.Theta.Positive.PureSite
