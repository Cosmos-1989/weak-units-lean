module
public import Geometry.PresheafImage
public import Geometry.FullReflection

@[expose] public section

/-! # The localization of presheaves at equivalences tested by local objects -/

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

open WeakUnits.Geometry.Localization (onArrows reflected inverted)
open Joyal.Marked (IsLocalization)
open Joyal.Image (Reflection)

variable (P : Presented I)

/-- The class of arrows specified using the original mapping spaces. -/
def mappingTests : MorphismProperty (Base (presheaves I)) :=
  fun _ _ f => P.tested f

theorem regular : P.ambientReflection.Regular :=
  fun x => (P.detect _).mp (P.unit_tested x.val)

theorem arrow_tests : reflected P.localize = P.mappingTests := by
  funext X Y f
  exact propext (P.detect f).symm

theorem reflection :
    Reflection (onArrows P.mappingTests) (inducedQuasi P.localize) (inducedQuasi P.includeAll) := by
  rw [← P.arrow_tests]
  exact P.regular.reflection _

def projectTypes : quasi (presheaves I) ⟶ P.localTypes :=
  inducedQuasi P.localize ≫ into (inducedQuasi P.includeAll)

/-- Projection from the objectwise localization satisfies the full universal property. -/
theorem localization : IsLocalization (onArrows P.mappingTests) P.projectTypes :=
  P.reflection.local_image P.full_localTypes

theorem localization_units : IsLocalization P.ambientReflection.Units (inducedQuasi P.localize) :=
  P.regular.units _

theorem localization_inverted : IsLocalization (inverted P.localize) (inducedQuasi P.localize) :=
  P.regular.all _

theorem nested_regular {P : Presented I} (h : ∀ X, P.models X → Q.models X) :
    (modelReflection h).Regular :=
  fun x => (P.detect _).mp (P.unit_tested x.val.obj)

def nestedProjection {P : Presented I} (h : ∀ X, P.models X → Q.models X) :
    quasi (Sites.models Q.models) ⟶ Essential (inducedQuasi (subModels h)) :=
  inducedQuasi (reflectModels Q P) ≫ into (inducedQuasi (subModels h))

theorem nested_localization {P : Presented I} (h : ∀ X, P.models X → Q.models X) :
    IsLocalization (onArrows (reflected (reflectModels Q P))) (nestedProjection h) :=
  ((nested_regular h).reflection _).local_image (fully_faithful h)

theorem truncate_localization (n : ℕ) :
    IsLocalization (onArrows (reflected (truncateTheta n))) (nestedProjection (top_complete n)) :=
  nested_localization (top_complete n)

open Cells Cells.Native

def realizePresheaves : quasi (Globular.source 4) ⟶ (topTheta 4).localTypes :=
  inducedQuasi (Sites.realize 4) ≫ into (inducedQuasi (topTheta 4).includeAll)

def choosePresheaves : (topTheta 4).localTypes ⟶ quasi (Globular.source 4) :=
  incl (inducedQuasi (topTheta 4).includeAll) ≫ inducedQuasi (topTheta 4).localize ≫
    inducedQuasi Sites.choose

theorem theorem_1_2_presheaves : SimplicialHo.Pair realizePresheaves choosePresheaves :=
  (topTheta 4).full_localTypes.compose
    WeakUnits.Geometry.Localization.theorem_1_2_localization.equivalence

end Presented
end
end WeakUnits.Geometry.Sites
