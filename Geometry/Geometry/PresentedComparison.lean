module
public import Geometry.PresentedAdjunction
public import Geometry.PresheafResults

@[expose] public section

/-! # Two-sided comparison for arbitrary diagrams with a presented class of local objects -/

namespace WeakUnits.Geometry.Sites
open CategoryTheory Opposite
open scoped Simplicial
noncomputable section
open Theta Theta.Site Theta.Positive
variable {I : Theta.Cat} {A B T : Full I}

namespace Presented
variable (P : Presented I)

open Ordinary (RelFun Relative DiagramInverses Change Zigzag)
open ObjectProperty (homMk)
open scoped WeakUnits.Geometry.Strings WeakUnits.Geometry.Sites
open WeakUnits.Geometry.Localization (Comparison compared)

def ambient : Relative.{1,0} where
  toCategory := Categories.read (Full I)
  weak a := P.tested a

theorem weak_laws : Rezk.WeakLaws (P.ambient) where
  compose {_ _ _ f g} h k :=
    (P.read_test (f ≫ g)).mpr ((Theory.laws P.condition).compose ((P.read_test f).mp h) ((P.read_test g).mp k))
  cancel {_ _ _ f g} h k :=
    (P.read_test f).mpr ((Theory.laws P.condition).cancel ((P.read_test g).mp h) ((P.read_test (f ≫ g)).mp k))

theorem ids : Rezk.Kan.MG.Ids (P.ambient) :=
  fun X => (P.read_test (𝟙 (show Full I from X))).mpr (Theory.ids P.condition (read X))

scoped instance : (Categories.weak (P.ambient)).IsMultiplicative :=
  Geometry.Strings.multiplicative (P.weak_laws) (P.ids)

def toModels : RelFun (P.ambient) (Sites.models P.models) where
  obj X := ⟨P.replacement.obj X,P.replaced X⟩
  map f := homMk (P.replacement.map f)
  one X := ObjectProperty.hom_ext _ (P.replacement.map_id X)
  mul f g := ObjectProperty.hom_ext _ (P.replacement.map_comp f g)
  weak f := (P.detect f).mp

def forget : RelFun (Sites.models P.models) (P.ambient) where
  obj X := X.obj
  map f := f.hom
  one _ := rfl
  mul _ _ := rfl
  weak {X Y} f := (P.on_models f.hom X.property Y.property).mpr

def enlarge : Change (.identity (P.ambient)) (P.toModels.follow (P.forget)) where
  val := P.unit.app
  weak := P.unit_tested
  natural f := P.unit.naturality f

def repeatModel : Change (.identity (Sites.models P.models)) (P.forget.follow (P.toModels)) where
  val X := homMk (P.unit.app X.obj)
  weak X := P.unit_weak X.property
  natural f := ObjectProperty.hom_ext _ (P.unit.naturality f.hom)

theorem forward : DiagramInverses (P.toModels) (P.forget) :=
  ⟨fun _ u => (Zigzag.step (P.enlarge)).pre u,.step (P.repeatModel)⟩

theorem backward : DiagramInverses (P.forget) (P.toModels) :=
  ⟨fun _ u => (Zigzag.step (P.repeatModel)).pre u,.step (P.enlarge)⟩

theorem comparison : Comparison (P.toModels) (P.forget) :=
  compared (Geometry.Strings.both (P.forward.localize_both (P.weak_laws)
    (laws _) (P.ids) (identities _)))

end Presented
end
end WeakUnits.Geometry.Sites
