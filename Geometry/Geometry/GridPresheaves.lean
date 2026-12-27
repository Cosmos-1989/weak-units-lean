module
public import Geometry.FullGridTarget
public import Geometry.PresheafLocalization

@[expose] public section

/-! # Localizing all multisimplicial spaces at objectwise weak equivalences -/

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

open WeakUnits.Geometry.Localization (ExactMarks exact_marks mult_of_detects onArrows reflected)
open Joyal.Marked (IsLocalization)
open Joyal.Image (Reflection)
open Sites.Presented (fibrantDiagrams basic_iff presheaves)
open scoped WeakUnits.Geometry.Sites.Presented
variable {F G : Diagrams n}

def allDiagrams (n : ℕ) : Relative.{1,0} where
  toCategory := Categories.read (Diagrams n)
  weak f := ∀ i, Small.weak (f.app i)

def onIndex (n : ℕ) : RelFun (allDiagrams n) (presheaves (product n)) where
  obj A := indexed A
  map f := indexedMap f
  one := (diagrams n).functor.map_id
  mul f g := (diagrams n).functor.map_comp f g
  weak f h := (basic_iff _).mpr ((evaluated f).mpr h)

theorem detects_index (n : ℕ) : Tamsamani.DetectsWeak (onIndex n) :=
  fun f => (basic_iff _).trans (evaluated f)

scoped instance (n : ℕ) : (weak (allDiagrams n)).IsMultiplicative :=
  mult_of_detects _ (detects_index n)

theorem exactIndex (n : ℕ) : ExactMarks (allDiagrams n) :=
  exact_marks (Relative.Saturated.of_detects (Relative.Saturated.of_detects
    (WeakUnits.Geometry.Localization.saturated_presheaves (fibrantDiagrams (product n)).agrees)
      _ (fibrantDiagrams _).detects_models) _ (detects_index n))

variable (P : Sites.Presented (product n))

def includeAll : RelFun (diagramModels P) (allDiagrams n) where
  obj X := X.obj
  map f := f.hom
  one _ := rfl
  mul _ _ := rfl
  weak f h := (evaluated f.hom).mp h

def localize : RelFun (allDiagrams n) (diagramModels P) where
  obj F := ⟨(reflect P).obj F,replaced P F⟩
  map f := homMk ((reflect P).map f)
  one F := ObjectProperty.hom_ext _ ((reflect P).map_id F)
  mul f g := ObjectProperty.hom_ext _ ((reflect P).map_comp f g)
  weak f w := (evaluated _).mpr ((detect P f).mp
    (P.inverts_pointwise (indexedMap f) ((evaluated f).mpr w)))

def ambientReflection : ReflectionData (localize P) (includeAll P) where
  unit := {
    app := fun X => (embed P).app X.val
    naturality := fun _ _ f => (embed P).naturality f }
  fixed y := on_model P y.val.property
  comparison := {
    app := fun X => homMk ((embed P).app X.val.obj)
    naturality := fun _ _ f => ObjectProperty.hom_ext _ ((embed P).naturality f.hom) }
  inverse y := (evaluated _).mpr (on_model P y.val.property)

theorem regular : (ambientReflection P).Regular :=
  fun x => (evaluated _).mpr ((detect P _).mp (test_unit P x.val))

theorem embed_iff (F : Diagrams n) :
    (∀ i, Small.weak (((embed P).app F).app i)) ↔
      Sites.pointwise (product n) (P.unit.app (indexed F)) := by
  let b := (eqToIso (commutes P).symm).app F
  have t : indexedMap ((embed P).app F) = P.unit.app (indexed F) ≫ b.hom :=
    NatTrans.congr_app (embed_map P) F
  let B := fibrantDiagrams (product n)
  rw [← evaluated,t,← basic_iff,← basic_iff,B.test_iff,B.test_iff,Functor.map_comp]
  exact isIso_comp_right_iff _ _

end
end WeakUnits.Geometry.Multi.Global
