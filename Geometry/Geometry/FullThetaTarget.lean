module
public import Geometry.PresentedFullImage
public import Geometry.FullImagePairs
public import Geometry.UniversalComparison

@[expose] public section

/-! # The full subquasicategory of complete Theta spaces cut out by top truncation -/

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

open Theta.Positive.Rect.Multi (all truncated)
open SimplicialHo (Pair)
open Cells Cells.Native

def completeTheta (n : ℕ) : Presented (theta n) where
  models := Complete
  condition := (all n).contains
  theory := Theory.complete n
  agrees := ⟨fun X => complete_iff X,fun h => h.1⟩

def topTheta (n : ℕ) : Presented (theta n) where
  models := spaces n
  condition := (truncated n).contains
  theory := Theory.truncated n
  agrees := theta_description n

def fibrantDiagrams (I : Theta.Cat) : Presented I where
  models := Fibrant
  condition := InjectiveFibrant
  theory := Theory.basic I
  agrees := ⟨fun X => fibrant_iff X,fun h => h⟩

abbrev allTheta (n : ℕ) := Sites.models (completeTheta n).models

theorem top_complete (n : ℕ) : ∀ X, (topTheta n).models X → (completeTheta n).models X :=
  fun _ h => h.1

def thetaInclusion (n : ℕ) : RelFun (thetaModels n) (allTheta n) :=
  subModels (top_complete n)

def truncateTheta (n : ℕ) : RelFun (allTheta n) (thetaModels n) :=
  reflectModels (completeTheta n) (topTheta n)

abbrev weakTheta (n : ℕ) := Essential (inducedQuasi (thetaInclusion n))

theorem thetaImage (n : ℕ) :
    FullImage (inducedQuasi (thetaInclusion n)) (inducedQuasi (truncateTheta n)) :=
  fully_faithful (top_complete n)

theorem theta_membership (n : ℕ) (x : Base (allTheta n)) :
    Range (inducedQuasi (thetaInclusion n)) ((quasiUnit (allTheta n)).app
      (op ⦋0⦌) (CategoryTheory.nerveEquiv.symm x)) ↔ Truncated x.val.obj :=
  (membership (top_complete n) x).trans ⟨And.right,fun k => ⟨x.val.property,k⟩⟩

def realizeIntoTheta : quasi (Globular.source 4) ⟶ weakTheta 4 :=
  inducedQuasi (Sites.realize 4) ≫ into (inducedQuasi (thetaInclusion 4))

def chooseFromTheta : weakTheta 4 ⟶ quasi (Globular.source 4) :=
  incl (inducedQuasi (thetaInclusion 4)) ≫ inducedQuasi (truncateTheta 4) ≫ inducedQuasi Sites.choose

theorem theorem_1_2_full : Pair realizeIntoTheta chooseFromTheta :=
  (thetaImage 4).compose WeakUnits.Geometry.Localization.theorem_1_2_localization.equivalence

theorem realizes_inclusion :
    realizeIntoTheta ≫ incl (inducedQuasi (thetaInclusion 4)) =
      inducedQuasi (Sites.realize 4) ≫ inducedQuasi (thetaInclusion 4) := by
  rw [realizeIntoTheta,Category.assoc,Joyal.Image.into_incl]

end Presented
end
end WeakUnits.Geometry.Sites
