module
public import Geometry.TruncatedLocalization
public import Geometry.PresheafResults

@[expose] public section

/-! # Two-sided localization of arbitrary Θ-presheaves at the truncated tests -/

namespace WeakUnits.Geometry.Sites
open CategoryTheory Opposite
open scoped Simplicial
noncomputable section
open Theta Theta.Site
variable {n : ℕ} {A B D T : Full (theta n)}

namespace Reflection
open Theta.Positive

open Ordinary (RelFun Relative DiagramInverses Change Zigzag)
open ObjectProperty (homMk)
open scoped WeakUnits.Geometry.Strings WeakUnits.Geometry.Sites
open WeakUnits.Geometry.Localization (Comparison compared)
open Cells.Native

def ambient (n : ℕ) : Relative.{1,0} where
  toCategory := Categories.read (Full (theta n))
  weak a := tested n a

theorem weak_laws (n : ℕ) : Rezk.WeakLaws (ambient n) where
  compose {_ _ _ f g} h k :=
    (read_test (f ≫ g)).mpr ((Models.laws n).compose ((read_test f).mp h) ((read_test g).mp k))
  cancel {_ _ _ f g} h k :=
    (read_test f).mpr ((Models.laws n).cancel ((read_test g).mp h) ((read_test (f ≫ g)).mp k))

theorem ids (n : ℕ) : Rezk.Kan.MG.Ids (ambient n) :=
  fun X => (read_test (𝟙 (show Full (theta n) from X))).mpr (Models.ids n (read X))

scoped instance (n : ℕ) : (Categories.weak (ambient n)).IsMultiplicative :=
  Geometry.Strings.multiplicative (weak_laws n) (ids n)

def toModels (n : ℕ) : RelFun (ambient n) (thetaModels n) where
  obj X := ⟨(replacement n).obj X,replaced X⟩
  map f := homMk ((replacement n).map f)
  one X := ObjectProperty.hom_ext _ ((replacement n).map_id X)
  mul f g := ObjectProperty.hom_ext _ ((replacement n).map_comp f g)
  weak f := (detect f).mp

def forget (n : ℕ) : RelFun (thetaModels n) (ambient n) where
  obj X := X.obj
  map f := f.hom
  one _ := rfl
  mul _ _ := rfl
  weak {X Y} f := (on_models f.hom X.property Y.property).mpr

def enlarge (n : ℕ) : Change (.identity (ambient n)) ((toModels n).follow (forget n)) where
  val := (unit n).app
  weak := unit_tested
  natural f := (unit n).naturality f

def repeatModel (n : ℕ) : Change (.identity (thetaModels n)) ((forget n).follow (toModels n)) where
  val X := homMk ((unit n).app X.obj)
  weak X := unit_weak X.property
  natural f := ObjectProperty.hom_ext _ ((unit n).naturality f.hom)

theorem forward (n : ℕ) : DiagramInverses (toModels n) (forget n) :=
  ⟨fun _ u => (Zigzag.step (enlarge n)).pre u,.step (repeatModel n)⟩

theorem backward (n : ℕ) : DiagramInverses (forget n) (toModels n) :=
  ⟨fun _ u => (Zigzag.step (repeatModel n)).pre u,.step (enlarge n)⟩

theorem comparison (n : ℕ) : Comparison (toModels n) (forget n) :=
  compared (Geometry.Strings.both ((forward n).localize_both (weak_laws n)
    (laws _) (ids n) (identities _)))

theorem globular : Comparison ((Sites.realize 4).follow (forget 4)) ((toModels 4).follow choose) :=
  compared (Geometry.Strings.both ((diagram_inverses.comp (backward 4)).localize_both
    Globular.source_laws (weak_laws 4) (Globular.identities 4) (ids 4)))

end Reflection
end
end WeakUnits.Geometry.Sites
