module
public import Geometry.PresentedFullImage
public import Geometry.GlobalComparison

@[expose] public section

/-! # The full image of a stronger condition on ordinary multisimplicial spaces -/

namespace WeakUnits.Geometry.Multi.Global
open CategoryTheory Opposite
open scoped Simplicial
noncomputable section
open Theta.Positive.Rect (product)
open Ordinary (Relative RelFun)
open ObjectProperty (homMk)
open Categories (Base weak localizer)
open scoped WeakUnits.Geometry.Strings WeakUnits.Geometry.Sites WeakUnits.Geometry.Multi
open WeakUnits.Geometry.Localization (quasi quasiUnit inducedQuasi UnitTransformation ReflectionData)
open Joyal.Image (FullImage Range Essential into incl)
variable {n : ℕ} {P Q : Sites.Presented (product n)}

abbrev diagramModels (P : Sites.Presented (product n)) :=
  pulled (diagrams n) P.models (Sites.pointwise (product n))

def toModelSite (P : Sites.Presented (product n)) :
    RelFun (diagramModels P) (Sites.models P.models) := change (diagrams n) _ _

theorem site_iso (P : Sites.Presented (product n)) : Rezk.Kan.RelativeIso (toModelSite P) :=
  isomorphism _ _ _

scoped instance (P : Sites.Presented (product n)) :
    (weak (diagramModels P)).IsMultiplicative :=
  WeakUnits.Geometry.Localization.mult_of_detects _ (Multi.detects (site_iso P))

theorem exactDiagrams (P : Sites.Presented (product n)) :
    WeakUnits.Geometry.Localization.ExactMarks (diagramModels P) :=
  WeakUnits.Geometry.Localization.exact_marks
    (Relative.Saturated.of_detects (WeakUnits.Geometry.Localization.saturated_presheaves P.agrees)
      _ (Multi.detects (site_iso P)))

def subModels (h : ∀ X, P.models X → Q.models X) :
    RelFun (diagramModels P) (diagramModels Q) where
  obj X := ⟨X.obj,h _ X.property⟩
  map f := homMk f.hom
  one _ := rfl
  mul _ _ := rfl
  weak _ := id

def truncateModels (Q P : Sites.Presented (product n)) :
    RelFun (diagramModels Q) (diagramModels P) where
  obj X := ⟨(reflect P).obj X.obj,replaced P _⟩
  map f := homMk ((reflect P).map f.hom)
  one X := ObjectProperty.hom_ext _ ((reflect P).map_id X.obj)
  mul f g := ObjectProperty.hom_ext _ ((reflect P).map_comp f.hom g.hom)
  weak {X Y} f w := (evaluated _).mpr ((detect P f.hom).mp
    ((P.read_test (indexedMap f.hom)).mpr
      (P.theory.of_pointwise ((Sites.pointwise_fibrant (indexedMap f.hom)
        (Q.agrees.fibrant X.property) (Q.agrees.fibrant Y.property)).mp w))))

def gridReflection (h : ∀ X, P.models X → Q.models X) :
    ReflectionData (truncateModels Q P) (subModels h) where
  unit := {
    app := fun X => homMk ((embed P).app X.val.obj)
    naturality := fun _ _ f => ObjectProperty.hom_ext _ ((embed P).naturality f.hom) }
  fixed y := (evaluated _).mpr (on_model P y.val.property)
  comparison := {
    app := fun X => homMk ((embed P).app X.val.obj)
    naturality := fun _ _ f => ObjectProperty.hom_ext _ ((embed P).naturality f.hom) }
  inverse y := (evaluated _).mpr (on_model P y.val.property)

theorem grid_member (h : ∀ X, P.models X → Q.models X) (x : Base (diagramModels Q)) :
    Range (inducedQuasi (subModels h)) ((quasiUnit (diagramModels Q)).app
      (op ⦋0⦌) (CategoryTheory.nerveEquiv.symm x)) ↔ P.models (indexed x.val.obj) := by
  refine ((gridReflection h).fixed_iff (exactDiagrams Q) x).trans ⟨?_,?_⟩
  · intro u
    exact (P.invariant (indexedMap ((embed P).app x.val.obj))
      (Q.agrees.fibrant x.val.property) (P.agrees.fibrant (replaced P _)) u).mpr (replaced P _)
  exact fun k => (evaluated _).mpr (on_model P k)

end
end WeakUnits.Geometry.Multi.Global
