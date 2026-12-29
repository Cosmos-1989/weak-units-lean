module
public import Geometry.RectangularQuillenTheorem
public import Geometry.GridModelCorollary

@[expose] public section

/-! # Relative functors induced by ordinary restriction and derived right Kan extension -/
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
    (h : AtSites P Q (rho n).toFun)
include h

theorem restrict_iff {X Y : Full (theta n)} (f : X ⟶ Y) :
    P.tested f ↔ tests Q ((restrictGrid n).map f) := by
  let := Recognition.model P
  let := structureOn Q
  exact (Recognition.equivalences P f).symm.trans
    (((compare P Q h).weak f).trans (Models.weak Q _))

theorem extend_iff {F G : Diagrams n} (p : F ⟶ G) :
    tests Q p ↔ P.tested ((extendGrid n).map ((reflect Q).map p)) := by
  let := Recognition.model P
  let := structureOn Q
  have k := (Models.replacement Q F).1
  have l := (Models.replacement Q G).1
  exact (Multi.Global.detect Q p).trans (((Models.on_fibrant Q _ k l).symm).trans
    (((compare P Q h).on_fibrant _ k l).trans (Recognition.equivalences P _)))

def leftRelative : RelFun P.ambient (Models.all Q) where
  obj := (restrictGrid n).obj
  map := (restrictGrid n).map
  one := (restrictGrid n).map_id
  mul := (restrictGrid n).map_comp
  weak f := (restrict_iff h f).mp

def rightRelative : RelFun (Models.all Q) P.ambient where
  obj := (reflect Q ⋙ extendGrid n).obj
  map := (reflect Q ⋙ extendGrid n).map
  one := (reflect Q ⋙ extendGrid n).map_id
  mul := (reflect Q ⋙ extendGrid n).map_comp
  weak f := (extend_iff h f).mp

theorem detects_both : Tamsamani.DetectsWeak (leftRelative h) ∧
    Tamsamani.DetectsWeak (rightRelative h) :=
  ⟨fun f => (restrict_iff h f).symm,fun f => (extend_iff h f).symm⟩

end
end WeakUnits.Geometry.Sites.Rectangular
