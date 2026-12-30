module
public import Geometry.PrescribedMappingTest

@[expose] public section

/-! # The comparison from the prescribed realization to rectangles in one five-simplex -/
namespace WeakUnits.Geometry.Sites.MarkedCompletion.Bivariant
open CategoryTheory Opposite
open Theta Theta.Site Theta.Positive
open Disks (globes)
noncomputable section
variable {n : ℕ}
open scoped Simplicial
open CategoryTheory.ComposableArrows (mk₀ mk₁ mk₅)
namespace Chain
variable (n : ℕ)

def fromPrescribed : (prescribedTest n).name ⟶ (mappingTest n).name :=
  ObjectProperty.homMk (prescribedIso n).inv

def across : (prescribedTest n).name ⟶ (gridTest n).name :=
  fromPrescribed n ≫ direct n

def extended : (nerve (Tests n)) _⦋5⦌ :=
  mk₅ (fromPrescribed n) (project n) (derive n) (pure n) (rows n)

theorem face_zero : (nerve (Tests n)).δ 0 (extended n) = simplex n := by
  exact ComposableArrows.precomp_δ₀ (simplex n) (fromPrescribed n)

theorem face_initial :
    (nerve (Tests n)).map (SimplexCategory.mkOfSucc (n := 5) 0).op
      (extended n) = mk₁ (fromPrescribed n) := by
  refine (ComposableArrows.mk₁_hom _).symm.trans ?_
  rfl

theorem extended_edge : (extended n).hom = across n :=
  congrArg (fun k => fromPrescribed n ≫ k) (long_edge n)

theorem face_across :
    (nerve (Tests n)).map (SimplexCategory.mkOfLe (n := 5) 0 5 (by decide)).op
      (extended n) = mk₁ (across n) := by
  refine (ComposableArrows.mk₁_hom _).symm.trans ?_
  exact congrArg mk₁ (extended_edge n)

end Chain
end
end WeakUnits.Geometry.Sites.MarkedCompletion.Bivariant
