module
public import Geometry.GridPresheaves
public import Geometry.FullTargetComparison

@[expose] public section

/-! # The full localization theorem for multisimplicial spaces -/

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

variable (P : Sites.Presented (product n))

def mappingTests : MorphismProperty (Base (allDiagrams n)) :=
  fun _ _ f => tests P f

theorem grid_tests : reflected (localize P) = mappingTests P := by
  funext X Y f
  exact propext ((evaluated _).trans (detect P f).symm)

abbrev localTypes := Essential (inducedQuasi (includeAll P))

def projectTypes : quasi (allDiagrams n) ⟶ localTypes P :=
  inducedQuasi (localize P) ≫ into (inducedQuasi (includeAll P))

theorem localization : IsLocalization (onArrows (mappingTests P)) (projectTypes P) := by
  rw [← grid_tests]
  exact ((regular P).reflection _).local_image (ambientReflection P).full

theorem type_iff (F : Diagrams n) :
    Range (inducedQuasi (includeAll P)) ((quasiUnit (allDiagrams n)).app
      (op ⦋0⦌) (CategoryTheory.nerveEquiv.symm ⟨F⟩)) ↔
        P.models ((fibrantDiagrams (product n)).replacement.obj (indexed F)) :=
  ((ambientReflection P).fixed_iff (exactIndex n) ⟨F⟩).trans
    ((embed_iff P F).trans (P.unit_on_basic _))

theorem on_fibrant (F : Diagrams n) (k : Sites.Fibrant (indexed F)) :
    Range (inducedQuasi (includeAll P)) ((quasiUnit (allDiagrams n)).app
      (op ⦋0⦌) (CategoryTheory.nerveEquiv.symm ⟨F⟩)) ↔ P.models (indexed F) :=
  ((ambientReflection P).fixed_iff (exactIndex n) ⟨F⟩).trans
    ((embed_iff P F).trans (P.iff_unit k).symm)

theorem nested_regular {P : Sites.Presented (product n)} (h : ∀ X, P.models X → Q.models X) :
    (gridReflection h).Regular :=
  fun x => (evaluated _).mpr ((detect P _).mp (test_unit P x.val.obj))

def projectComplete (n : ℕ) : quasi (allComplete n) ⟶ weakGrid n :=
  inducedQuasi (truncateGrid n) ≫ into (inducedQuasi (gridInclusion n))

theorem truncate_localization (n : ℕ) :
    IsLocalization (onArrows (reflected (truncateGrid n))) (projectComplete n) :=
  ((nested_regular (truncated_complete n)).reflection _).local_image (gridImage n)

def intoDiagrams (n : ℕ) : quasi (tamsamani n) ⟶ localTypes (truncatedGrid n) :=
  inducedQuasi (forward n) ≫ into (inducedQuasi (includeAll (truncatedGrid n)))

def outOfDiagrams (n : ℕ) : localTypes (truncatedGrid n) ⟶ quasi (tamsamani n) :=
  incl (inducedQuasi (includeAll (truncatedGrid n))) ≫
    inducedQuasi (localize (truncatedGrid n)) ≫ inducedQuasi (D n)

theorem proposition_15_1_presheaves (n : ℕ) :
    SimplicialHo.Pair (intoDiagrams n) (outOfDiagrams n) :=
  (ambientReflection (truncatedGrid n)).full.compose
    (WeakUnits.Geometry.Localization.proposition_15_1_localization n).equivalence

end
end WeakUnits.Geometry.Multi.Global
