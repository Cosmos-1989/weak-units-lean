module
public import Geometry.TwoLocalizationTriangles
public import Geometry.GridFibreNaturality

@[expose] public section

/-! # Matching all prescribed hom fibres in the functor used for the corollary -/

namespace WeakUnits.Geometry.Localization.Wreath.Tuples
open CategoryTheory Opposite Categories Bisimplicial
open scoped Simplicial
open scoped WeakUnits.Geometry.Strings WeakUnits.Geometry.Localization.Diagrams
open Ordinary (Relative RelFun DiagramInverses Zigzag)
open Theta.Direct (UniversalRealization Presentation backward spaces space_laws space_ids)
open Theta.Direct.Grid
open Theta.Positive.Rect.Direct (models)
open Tamsamani.Recursive.Essential (tupleSets)
open Cells.Algebraic (source)
noncomputable section
open Joyal.Marked (IsLocalization)
open SimplicialHo (Related)

open Theta Theta.Site Theta.Direct.Grid.Fibres
open GridBoundary (comparison onGlobe onBox Detects Commutes)
open RecognitionTest.LabelMap (weakHomotopy)
variable (R : UniversalRealization) {m : ℕ} {A B : source.Obj}

def bridge (A : source.Obj) : Bridge (R.obj A)
    (((R.functor.follow (restrictGrid 4)).obj A).val) :=
  fromTheta (R.object A)

def square (f : source.Hom A B) : Square (bridge R A) (bridge R B) :=
  thetaSquare (X := R.object A) (Y := R.object B) (R.map f)

theorem on_cell {Y : Pre (theta m)} (u : Globes (R.obj A) m Y)
    (t : (Theta.Positive.Rect.product m).Obj) :
    let z := GridBoundary.comparison (bridge R A) u t
    RealizedEquivalence z ∧ weakHomotopy (Geometry.realize z).hom :=
  (GridBoundary.equivalence (bridge R A) u t).2.2

theorem on_arrow (f : source.Hom A B) {Y : Pre (theta m)} (u : Globes (R.obj A) m Y)
    (t : (Theta.Positive.Rect.product m).Obj) :
    let s := square R f
    let g := (Geometry.realize (onGlobe s u t)).hom
    let h := (Geometry.realize (onBox s u t)).hom
    let v := (Geometry.realize (GridBoundary.comparison (bridge R A) u t)).hom
    let w := (Geometry.realize (GridBoundary.comparison (bridge R B) (s.descend u).bound t)).hom
    Commutes g h v w ∧ Detects g h v ∧
      (source.weak f → weakHomotopy g ∧ weakHomotopy h) := by
  refine ⟨GridBoundary.naturality (square R f) u t,GridBoundary.detects (square R f) u t,?_⟩
  intro d
  have k := GridBoundary.preserves (square R f) u t
    ((Theta.Direct.weak_iff (X := R.object A) (Y := R.object B) (R.map f)).mp
      ((R.detects_map f).mpr d))
  exact ⟨k.1.2,k.2.2⟩

end
end WeakUnits.Geometry.Localization.Wreath.Tuples
