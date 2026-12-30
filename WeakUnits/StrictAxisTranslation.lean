module
public import WeakUnits.TypedTriangleProducts
public import WeakUnits.InternalCompositionAxes
public import WeakUnits.StrictCellHistories

@[expose] public section

/-! # The three intrinsic composition operations are computed in the based history model -/
namespace WeakUnits.StrictTower.Globes.Internal.Computad
open Theta Theta.Site Theta.Collapse
open StrictTower.Computad
open Rewriting.Computad Rewriting.Computad.Occurrences
open Interval.Enriched.Boundary (Based)
open Interval.Stack (Label)
open Rewriting.Strict3 (Sheet)
noncomputable section
variable (P : Internal.Computad)

open Theta.Strings Theta.Collapse.Wreath
open Rewriting (Axis)
variable {a b c : (cells 3 3).obj P.T}

def encode : SetIso P.nerve P.C.nerve₃ :=
  P.restriction.trans P.partitions.present₃.iso

theorem encoded (a : (cells 3 3).obj P.T) :
    P.encode.to.app (x := (topGlobe 3).obj) ((globular 3 3).name a) = P.spatial a :=
  congrArg P.partitions.read₃ (P.lower_eq ((globular 3 3).name a))

theorem row (h : axis₀ 2 P.T a b c) :
    Axis.horizontal.lower (P.top a).val (P.top b).val = (P.top c).val := by
  apply Rewriting.Computad.row_product (a := P.spatial a) (b := P.spatial b) (c := P.spatial c)
  rw [← P.encoded,← P.encoded,← P.encoded]
  exact (axis₀_triangle 2 h).map P.encode.to

theorem column (h : axis₁ 1 P.T a b c) :
    Axis.vertical.Fits (P.top a).val.src (P.top b).val.src ∧
      Axis.vertical.lower (P.top a).val (P.top b).val = (P.top c).val := by
  apply Rewriting.Computad.column_product (a := P.spatial a) (b := P.spatial b) (c := P.spatial c)
  rw [← P.encoded,← P.encoded,← P.encoded]
  exact (axis₁_triangle 1 h).map (P.encode.to.pull (suspension (theta 2)))

theorem sequence (h : axis₂ 0 P.T a b c) :
    (P.top a).val.dst = (P.top b).val.src ∧
      (P.top a).val.seq (P.top b).val = (P.top c).val := by
  apply Rewriting.Computad.top_product (a := P.spatial a) (b := P.spatial b) (c := P.spatial c)
  rw [← P.encoded,← P.encoded,← P.encoded]
  exact (axis₂_triangle 0 h).map
    ((P.encode.to.pull (suspension (theta 2))).pull (suspension (theta 1)))

end
end WeakUnits.StrictTower.Globes.Internal.Computad
