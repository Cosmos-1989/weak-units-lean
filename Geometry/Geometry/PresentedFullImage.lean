module
public import Geometry.FullRelativeImage
public import Geometry.PresentedComparison
public import WeakUnits.PresentedRetracts

@[expose] public section

/-! # Nested classes of local objects give full subquasicategories -/

namespace WeakUnits.Geometry.Sites
open CategoryTheory Opposite
open scoped Simplicial
noncomputable section
open Theta Theta.Site Theta.Positive
open Ordinary (Relative RelFun)
open ObjectProperty (homMk)
open Categories (Base weak localizer)
open scoped WeakUnits.Geometry.Strings WeakUnits.Geometry.Sites
open WeakUnits.Geometry.Localization (quasi quasiUnit inducedQuasi UnitTransformation ReflectionData)
open Joyal.Image (FullImage Range Essential into incl)

namespace Presented
variable {I : Theta.Cat} {A B T : Full I} {P Q : Presented I}

theorem iff_unit (P : Presented I) (h : Fibrant A) :
    P.models A ↔ pointwise I (P.unit.app A) := by
  rw [P.agrees.objects,pointwise_fibrant _ h (P.agrees.fibrant (P.replaced A))]
  exact (P.theory.unit_iff ((fibrant_iff _).mp h)).symm

theorem invariant (P : Presented I) (f : A ⟶ B) (h : Fibrant A) (k : Fibrant B)
    (w : pointwise I f) : P.models A ↔ P.models B := by
  rw [P.agrees.objects,P.agrees.objects]
  exact P.theory.invariant (readMap f) ((fibrant_iff _).mp h) ((fibrant_iff _).mp k)
    ((pointwise_fibrant f h k).mp w)

/-- Inclusion of the stronger class of objects into the weaker one. -/
def subModels (h : ∀ X, P.models X → Q.models X) :
    RelFun (Sites.models P.models) (Sites.models Q.models) where
  obj X := ⟨X.obj,h _ X.property⟩
  map f := homMk f.hom
  one _ := rfl
  mul _ _ := rfl
  weak _ := id

def reflectModels (Q P : Presented I) :
    RelFun (Sites.models Q.models) (Sites.models P.models) where
  obj X := ⟨P.replacement.obj X.obj,P.replaced _⟩
  map f := homMk (P.replacement.map f.hom)
  one X := ObjectProperty.hom_ext _ (P.replacement.map_id X.obj)
  mul f g := ObjectProperty.hom_ext _ (P.replacement.map_comp f.hom g.hom)
  weak {X Y} f w := (P.detect f.hom).mp ((P.read_test f.hom).mpr
    (P.theory.of_pointwise ((pointwise_fibrant f.hom (Q.agrees.fibrant X.property)
      (Q.agrees.fibrant Y.property)).mp w)))

def modelReflection (h : ∀ X, P.models X → Q.models X) :
    ReflectionData (reflectModels Q P) (subModels h) where
  unit := {
    app := fun X => homMk (P.unit.app X.val.obj)
    naturality := fun _ _ f => ObjectProperty.hom_ext _ (P.unit.naturality f.hom) }
  fixed y := P.unit_weak y.val.property
  comparison := {
    app := fun X => homMk (P.unit.app X.val.obj)
    naturality := fun _ _ f => ObjectProperty.hom_ext _ (P.unit.naturality f.hom) }
  inverse y := P.unit_weak y.val.property

theorem fully_faithful (h : ∀ X, P.models X → Q.models X) :
    FullImage (inducedQuasi (subModels h)) (inducedQuasi (reflectModels Q P)) :=
  (modelReflection h).full

theorem membership (h : ∀ X, P.models X → Q.models X) (x : Base (Sites.models Q.models)) :
    Range (inducedQuasi (subModels h)) ((quasiUnit (Sites.models Q.models)).app
      (op ⦋0⦌) (CategoryTheory.nerveEquiv.symm x)) ↔ P.models x.val.obj :=
  ((modelReflection h).fixed_iff (WeakUnits.Geometry.Localization.exact_marks
    (WeakUnits.Geometry.Localization.saturated_presheaves Q.agrees)) x).trans
      (P.iff_unit (Q.agrees.fibrant x.val.property)).symm

end Presented
end
end WeakUnits.Geometry.Sites
