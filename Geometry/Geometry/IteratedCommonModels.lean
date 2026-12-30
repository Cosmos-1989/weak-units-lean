module
public import Geometry.IteratedWreathTriangles

@[expose] public section

/-! # Two common full subcategories with the same comparison on both sides -/
namespace WeakUnits.Geometry.Localization.Wreath.Successive
open CategoryTheory Opposite Categories
open scoped Simplicial
noncomputable section
open Ordinary (Relative RelFun DiagramInverses Zigzag)
open Theta.Direct (spaces space_laws space_ids backward UniversalRealization)
open scoped WeakUnits.Geometry.Strings WeakUnits.Geometry.Sites WeakUnits.Geometry.Multi
open scoped WeakUnits.Geometry.Multi.Iteration.Iterated.Level
open scoped WeakUnits.Geometry.Sites.Presented WeakUnits.Geometry.Multi.Global
open scoped WeakUnits.Geometry.Terminal WeakUnits.Geometry.Localization.Intrinsic
open Multi.Iteration.Iterated (Level stages)
open Sites.Presented (thetaInclusion allTheta)
open Multi.Global (gridInclusion allComplete)
open SimplicialHo (Related)
open Cells
open Joyal.Marked (IsLocalization)
open Theta.Direct.Grid
open Tamsamani.Recursive.Essential (tupleSets)
open Tuples (Results results)
variable {n : ℕ}
variable (T : Level 4) (R : UniversalRealization)

variable {Y : SSet.{1}}

theorem common_theta {j : original (allTheta 4) ⟶ Y}
    (h : IsLocalization (marked (allTheta 4)) j) :
    ∃ (c : original Algebraic.source ⟶ Tuples.commonTheta j)
      (t : original T.relative ⟶ Tuples.commonTheta j),
      c ≫ forgetProperty j (thetaCondition 4) = originalMap (ambientOf R.functor) ≫ j ∧
      t ≫ forgetProperty j (thetaCondition 4) = originalMap (onTheta T) ≫ j ∧
      ∀ S : UniversalRealization, OverTarget (forward T S) (reverse T) c t := by
  obtain ⟨c,⟨a,v⟩,_⟩ := (marked_full R).localizes h
  obtain ⟨t,⟨b,w⟩,_⟩ := (direct_image T).localizes h
  refine ⟨c,t,v,w,fun S => ⟨a,b,?_,?_⟩⟩
  · apply Joyal.Image.full_related (P := RepresentsProperty j (thetaCondition 4))
    change Related (c ≫ forgetProperty j _) ((originalMap (forward T S) ≫ t) ≫ forgetProperty j _)
    rw [v,Category.assoc,w]
    exact Changes.under h (across_theta T R S)
  apply Joyal.Image.full_related (P := RepresentsProperty j (thetaCondition 4))
  change Related (t ≫ forgetProperty j _) ((originalMap (reverse T) ≫ c) ≫ forgetProperty j _)
  rw [w,Category.assoc,v]
  exact Changes.under h (back_theta T R)

theorem common_grid {j : original (allComplete 4) ⟶ Y}
    (h : IsLocalization (marked (allComplete 4)) j) :
    ∃ (c : original Algebraic.source ⟶ targetOf j (gridCondition 4))
      (t : original T.relative ⟶ targetOf j (gridCondition 4)),
      c ≫ forgetProperty j (gridCondition 4) = originalMap (completeGridOf R) ≫ j ∧
      t ≫ forgetProperty j (gridCondition 4) = originalMap (onGrid T) ≫ j ∧
      ∀ S : UniversalRealization, OverTarget (forward T S) (reverse T) c t := by
  obtain ⟨c,⟨a,v⟩,_⟩ := (grid_full R).localizes h
  obtain ⟨t,⟨b,w⟩,_⟩ := (grid_image T).localizes h
  refine ⟨c,t,v,w,fun S => ⟨a,b,?_,?_⟩⟩
  · apply Joyal.Image.full_related (P := RepresentsProperty j (gridCondition 4))
    change Related (c ≫ forgetProperty j _) ((originalMap (forward T S) ≫ t) ≫ forgetProperty j _)
    rw [v,Category.assoc,w]
    exact Changes.under h ((forward_triangle T R S).post (gridInclusion 4))
  apply Joyal.Image.full_related (P := RepresentsProperty j (gridCondition 4))
  change Related (t ≫ forgetProperty j _) ((originalMap (reverse T) ≫ c) ≫ forgetProperty j _)
  rw [w,Category.assoc,v]
  exact Changes.under h ((backward_triangle T R).post (gridInclusion 4))

end
end WeakUnits.Geometry.Localization.Wreath.Successive
