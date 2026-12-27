module
public import Geometry.FullGridImage
public import Geometry.FullImagePairs
public import Geometry.UniversalComparison

@[expose] public section

/-! # Proposition 15.1 as a comparison with the full subquasicategory of complete n-fold spaces -/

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

open SimplicialHo (Pair)
open Theta.Positive.Rect.Direct (TopDiscrete)

abbrev allComplete (n : ℕ) := diagramModels (unrestricted n)

theorem truncated_complete (n : ℕ) :
    ∀ X, (truncatedGrid n).models X → (unrestricted n).models X :=
  fun _ h => h.1

def gridInclusion (n : ℕ) : RelFun (complete n) (allComplete n) :=
  subModels (truncated_complete n)

def truncateGrid (n : ℕ) : RelFun (allComplete n) (complete n) :=
  truncateModels (unrestricted n) (truncatedGrid n)

abbrev weakGrid (n : ℕ) := Essential (inducedQuasi (gridInclusion n))

theorem gridImage (n : ℕ) :
    FullImage (inducedQuasi (gridInclusion n)) (inducedQuasi (truncateGrid n)) :=
  (gridReflection (truncated_complete n)).full

theorem grid_membership (n : ℕ) (x : Base (allComplete n)) :
    Range (inducedQuasi (gridInclusion n)) ((quasiUnit (allComplete n)).app
      (op ⦋0⦌) (CategoryTheory.nerveEquiv.symm x)) ↔
        TopDiscrete n (Sites.read (indexed x.val.obj)) :=
  (grid_member (truncated_complete n) x).trans ⟨And.right,fun k => ⟨x.val.property,k⟩⟩

def intoGrid (n : ℕ) : quasi (tamsamani n) ⟶ weakGrid n :=
  inducedQuasi (forward n) ≫ into (inducedQuasi (gridInclusion n))

def outOfGrid (n : ℕ) : weakGrid n ⟶ quasi (tamsamani n) :=
  incl (inducedQuasi (gridInclusion n)) ≫ inducedQuasi (truncateGrid n) ≫ inducedQuasi (D n)

theorem proposition_15_1_full (n : ℕ) : Pair (intoGrid n) (outOfGrid n) :=
  (gridImage n).compose (WeakUnits.Geometry.Localization.proposition_15_1_localization n).equivalence

theorem grid_inclusion (n : ℕ) :
    intoGrid n ≫ incl (inducedQuasi (gridInclusion n)) =
      inducedQuasi (forward n) ≫ inducedQuasi (gridInclusion n) := by
  rw [intoGrid,Category.assoc,Joyal.Image.into_incl]

end
end WeakUnits.Geometry.Multi.Global
