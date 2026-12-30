module
public import Geometry.RecursiveCompletion

@[expose] public section

/-! # Proposition 15.1 for the relative category defined by the categorical Segal conditions -/
namespace WeakUnits.Geometry.Multi.Iteration
open CategoryTheory Opposite
open scoped Simplicial CategoryTheory.Prod
open Tamsamani Tamsamani.Recursive Tamsamani.Recursive.Essential
noncomputable section
variable {n m : ℕ}
open Tamsamani.Transfer CategoryTheory.Limits
open ObjectProperty (homMk)
variable {A B : Rows (n+1)}
variable {C : Type 1} [Category.{0} C]
namespace RecursiveModel
open Ordinary (Relative RelFun DiagramInverses)
open Rezk.Kan (RelativeIso)
open scoped WeakUnits.Geometry.Strings WeakUnits.Geometry.Sites WeakUnits.Geometry.Multi
open scoped WeakUnits.Geometry.Terminal WeakUnits.Geometry.Localization.Intrinsic
open scoped WeakUnits.Geometry.Sites.Presented
open WeakUnits.Geometry.Localization (Comparison compared LocalizedComparison Independent
  quasi inducedQuasi)
open Cells.Native

open Joyal.Image (into incl Range)
open scoped WeakUnits.Geometry.Multi.Global
open Global (gridInclusion truncateGrid weakGrid allComplete)

def intoGrid (n : ℕ) : quasi (category n) ⟶ weakGrid n :=
  inducedQuasi (realize n) ≫ into (inducedQuasi (gridInclusion n))

def outOfGrid (n : ℕ) : weakGrid n ⟶ quasi (category n) :=
  incl (inducedQuasi (gridInclusion n)) ≫ inducedQuasi (truncateGrid n) ≫
    inducedQuasi (components n)

theorem commutes (n : ℕ) :
    intoGrid n ≫ incl (inducedQuasi (gridInclusion n)) =
      inducedQuasi (realize n) ≫ inducedQuasi (gridInclusion n) := by
  rw [intoGrid,Category.assoc,Joyal.Image.into_incl]

/-- The right-hand side is the full subquasicategory on the image
of the truncated models. Membership at a complete diagram is exactly
the iterated top hom test. -/
theorem proposition_15_1 (n : ℕ) :
    LocalizedComparison (realize n) (components n) ∧
    SimplicialHo.Pair (intoGrid n) (outOfGrid n) ∧
    ∀ X : Categories.Base (allComplete n),
      Range (inducedQuasi (gridInclusion n))
        ((WeakUnits.Geometry.Localization.quasiUnit (allComplete n)).app
          (op ⦋0⦌) (CategoryTheory.nerveEquiv.symm X)) ↔
        Theta.Positive.Rect.Direct.TopDiscrete n (Sites.read (Global.indexed X.val.obj)) :=
  ⟨(comparison n).localizedComparison,
    (Global.gridImage n).compose (comparison n).localizedComparison.equivalence,
    Global.grid_membership n⟩

end RecursiveModel
end
end WeakUnits.Geometry.Multi.Iteration
