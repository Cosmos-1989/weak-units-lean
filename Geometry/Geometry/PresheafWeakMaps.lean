module
public import Geometry.FullThetaTarget
public import WeakUnits.DerivedModelTest

@[expose] public section

/-! # Objectwise weak equivalences on arbitrary diagrams -/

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

theorem basic_iff (a : A ⟶ B) : (fibrantDiagrams I).tested a ↔ pointwise I a :=
  ((fibrantDiagrams I).read_test a).trans ((ObjectKan.characterization (readMap a)).trans
    (pointwise_iff _).symm)

theorem inverts_pointwise (P : Presented I) (a : A ⟶ B) (w : pointwise I a) : P.tested a :=
  (P.read_test a).mpr (ObjectKan.weak_inverts P.theory ((pointwise_iff a).mp w))

theorem detects_models (P : Presented I) : Tamsamani.DetectsWeak P.toModels :=
  fun f => (P.detect f).symm

theorem exact_ambient (P : Presented I) : ExactMarks P.ambient :=
  exact_marks (Relative.Saturated.of_detects (saturated_presheaves P.agrees) _
    P.detects_models)

theorem pointwise_unit (P : Presented I) {a : A ⟶ B} (w : pointwise I a) (b : Fibrant B) :
    pointwise I (P.unit.app A) ↔ P.models B :=
  (pointwise_iff _).trans ((P.theory.weak_rep (a := readMap a) ((pointwise_iff a).mp w)
    ((fibrant_iff _).mp b)).trans (P.agrees.objects _).symm)

theorem unit_on_basic (P : Presented I) (A : Full I) :
    pointwise I (P.unit.app A) ↔ P.models ((fibrantDiagrams I).replacement.obj A) :=
  P.pointwise_unit ((basic_iff _).mp ((fibrantDiagrams I).unit_tested A))
    ((fibrantDiagrams I).replaced A)

theorem unit_exists (P : Presented I) (A : Full I) :
    pointwise I (P.unit.app A) ↔ ∃ (B : Full I) (f : A ⟶ B), pointwise I f ∧ P.models B := by
  refine ⟨fun h => ⟨_,_,h,P.replaced A⟩,?_⟩
  rintro ⟨B,f,w,k⟩
  exact (P.pointwise_unit w (P.agrees.fibrant k)).mpr k

end Presented
end
end WeakUnits.Geometry.Sites
