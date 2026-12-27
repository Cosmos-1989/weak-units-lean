module
public import Geometry.PresheafWeakMaps

@[expose] public section

/-! # Recovering local diagrams inside all simplicial presheaves -/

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

open WeakUnits.Geometry.Localization (ExactMarks exact_marks saturated_presheaves)
open scoped WeakUnits.Geometry.Sites.Presented

/-- The objects are all simplicial presheaves, with no fibrancy assumption.
The marking is objectwise weak equivalence by `basic_iff`. -/
abbrev presheaves (I : Theta.Cat) := (fibrantDiagrams I).ambient

def includeAll (P : Presented I) : RelFun (Sites.models P.models) (presheaves I) where
  obj X := X.obj
  map f := f.hom
  one _ := rfl
  mul _ _ := rfl
  weak _ w := (basic_iff _).mpr w

def localize (P : Presented I) : RelFun (presheaves I) (Sites.models P.models) where
  obj A := ⟨P.replacement.obj A,P.replaced A⟩
  map f := homMk (P.replacement.map f)
  one A := ObjectProperty.hom_ext _ (P.replacement.map_id A)
  mul f g := ObjectProperty.hom_ext _ (P.replacement.map_comp f g)
  weak f w := (P.detect f).mp (P.inverts_pointwise f ((basic_iff f).mp w))

def ambientReflection (P : Presented I) : ReflectionData P.localize P.includeAll where
  unit := {
    app := fun X => P.unit.app X.val
    naturality := fun _ _ f => P.unit.naturality f }
  fixed y := (basic_iff _).mpr (P.unit_weak y.val.property)
  comparison := {
    app := fun X => homMk (P.unit.app X.val.obj)
    naturality := fun _ _ f => ObjectProperty.hom_ext _ (P.unit.naturality f.hom) }
  inverse y := P.unit_weak y.val.property

abbrev localTypes (P : Presented I) := Essential (inducedQuasi P.includeAll)

theorem full_localTypes (P : Presented I) :
    FullImage (inducedQuasi P.includeAll) (inducedQuasi P.localize) :=
  P.ambientReflection.full

theorem range_iff (P : Presented I) (A : Full I) :
    Range (inducedQuasi P.includeAll) ((quasiUnit (presheaves I)).app
      (op ⦋0⦌) (CategoryTheory.nerveEquiv.symm ⟨A⟩)) ↔ pointwise I (P.unit.app A) :=
  (P.ambientReflection.fixed_iff (fibrantDiagrams I).exact_ambient ⟨A⟩).trans (basic_iff _)

theorem type_iff (P : Presented I) (A : Full I) :
    Range (inducedQuasi P.includeAll) ((quasiUnit (presheaves I)).app
      (op ⦋0⦌) (CategoryTheory.nerveEquiv.symm ⟨A⟩)) ↔
        P.models ((fibrantDiagrams I).replacement.obj A) :=
  (P.range_iff A).trans (P.unit_on_basic A)

theorem on_fibrant (P : Presented I) (h : Fibrant A) :
    Range (inducedQuasi P.includeAll) ((quasiUnit (presheaves I)).app
      (op ⦋0⦌) (CategoryTheory.nerveEquiv.symm ⟨A⟩)) ↔ P.models A :=
  (P.range_iff A).trans (P.iff_unit h).symm

end Presented
end
end WeakUnits.Geometry.Sites
