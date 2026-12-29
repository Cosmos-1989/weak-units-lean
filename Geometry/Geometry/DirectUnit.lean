module
public import Geometry.DirectRestriction

@[expose] public section

/-! # The transpose of grid completion and the counit on completed grids -/
namespace WeakUnits.Geometry.Sites.Rectangular
open CategoryTheory Opposite Limits HomotopicalAlgebra
open Theta Theta.Site Theta.Positive Theta.Positive.Rect
open scoped Simplicial
noncomputable section
open WeakUnits.Geometry.Multi (Diagrams diagrams)
open WeakUnits.Geometry.Multi.Global (unrestricted truncatedGrid indexed indexedMap)
open WeakUnits.Geometry.Multi.Global.Models (structureOn)
open Presented (completeTheta topTheta)
variable {n : ℕ}
open Ordinary (Relative RelFun DiagramInverses Change Zigzag)
open WeakUnits.Geometry.Multi.Global
open WeakUnits.Geometry.Localization (Comparison compared LocalizedComparison Independent)
open scoped WeakUnits.Geometry.Strings WeakUnits.Geometry.Sites WeakUnits.Geometry.Multi
open scoped WeakUnits.Geometry.Terminal WeakUnits.Geometry.Localization.Intrinsic
open scoped WeakUnits.Geometry.Sites.Presented

variable {P : Presented (theta n)} {Q : Presented (product n)}

def resolution (Q : Presented (product n)) : RelFun (Models.all Q) (Models.all Q) where
  obj := (reflect Q).obj
  map := (reflect Q).map
  one := (reflect Q).map_id
  mul := (reflect Q).map_comp
  weak f w := Q.inverts_pointwise (indexedMap _) ((evaluated _).mpr ((detect Q f).mp w))

def resolve (Q : Presented (product n)) : Change (.identity (Models.all Q)) (resolution Q) where
  val := (embed Q).app
  weak := test_unit Q
  natural f := (embed Q).naturality f

variable (h : AtSites P Q (rho n).toFun)

def into : Change (.identity P.ambient) ((leftRelative h).follow (rightRelative h)) where
  val X := (grid n).homEquiv X _ ((embed Q).app ((restrictGrid n).obj X))
  weak X := by
    let := Recognition.model P
    let := structureOn Q
    have t := Models.replacement Q ((restrictGrid n).obj X)
    exact (Recognition.equivalences P _).mp ((compare P Q h).derived_unit t.1 _ t.2.2)
  natural f := (grid n).homEquiv_naturality_left_square f _ _ _
    ((embed Q).naturality ((restrictGrid n).map f))

def out : Change ((rightRelative h).follow (leftRelative h)) (resolution Q) where
  val F := (grid n).counit.app ((reflect Q).obj F)
  weak F := by
    let := Recognition.model P
    let := structureOn Q
    exact (Models.weak Q _).mp ((compare P Q h).counit (Models.replacement Q F).1)
  natural f := (grid n).counit.naturality ((reflect Q).map f)

theorem direct_diagrams : DiagramInverses (leftRelative h) (rightRelative h) :=
  ⟨fun _ u => (Zigzag.step (into h)).pre u,
    .join (.step (resolve Q)) (.rev (.step (out h)))⟩

end
end WeakUnits.Geometry.Sites.Rectangular
