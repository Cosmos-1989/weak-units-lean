module
public import Geometry.WreathTupleImage
public import Geometry.TrianglesGiveInverses

@[expose] public section

/-! # A fixed pair of units for the labelled comparison in Corollary 15.2 -/
namespace WeakUnits.Geometry.Localization.Wreath.Tuples
open CategoryTheory Opposite Categories
open scoped Simplicial
noncomputable section
open Ordinary (Relative RelFun DiagramInverses)
open Theta.Direct (spaces space_laws space_ids backward)
open scoped WeakUnits.Geometry.Strings WeakUnits.Geometry.Sites
open Sites (thetaModels theta_description intrinsic chooseIntrinsic)
open Sites.Presented (thetaInclusion truncateTheta weakTheta thetaImage allTheta)
open SimplicialHo (Pair Related)
open Joyal.Image (into incl Range)
open Cells
open Theta.Direct (UniversalRealization)
open Cells.Native
open Joyal.Marked (IsLocalization)
open Ordinary.Relative (Saturated)
open Theta.Direct.Grid
open Tamsamani.Recursive.Essential (tupleSets)
open SimplicialHo (Categorical)
variable {n : ℕ}

variable (R : UniversalRealization) {Y : SSet.{1}}
    {j : original (allTheta 4) ⟶ Y}

abbrev commonTheta (j : original (allTheta 4) ⟶ Y) := targetOf j (thetaCondition 4)

theorem forward_change (S : UniversalRealization) :
    Ordinary.Zigzag (ambientOf R.functor)
      ((tuples S.functor).follow (completedSets 4)) :=
  (changes R S).join (((theta_triangle S.functor).post (present 4)).post (thetaInclusion 4))

theorem backward_change :
    Ordinary.Zigzag (completedSets 4)
      ((sectionOf backward).follow (ambientOf R.functor)) :=
  ((R.compared.2.pre (fromSets 4)).post (present 4)).post (thetaInclusion 4)

/-- Fix both units before varying the completion. The two triangles
then hold simultaneously for every realization of the marked nerve. -/
theorem common_target (h : IsLocalization (marked (allTheta 4)) j) :
    ∃ (c : original Algebraic.source ⟶ commonTheta j)
      (t : original (tupleSets.{0} 4) ⟶ commonTheta j),
      c ≫ forgetProperty j (thetaCondition 4) = originalMap (ambientOf R.functor) ≫ j ∧
      t ≫ forgetProperty j (thetaCondition 4) = originalMap (completedSets 4) ≫ j ∧
      ∀ S : UniversalRealization,
        OverTarget (tuples S.functor) (sectionOf backward) c t := by
  obtain ⟨c,⟨a,v⟩,_⟩ := (marked_full R).localizes h
  obtain ⟨t,⟨b,w⟩,_⟩ := (sets_full 4).localizes h
  refine ⟨c,t,v,w,fun S => ⟨a,b,?_,?_⟩⟩
  · apply Joyal.Image.full_related (P := RepresentsProperty j (thetaCondition 4))
    change Related (c ≫ forgetProperty j _) ((originalMap (tuples S.functor) ≫ t) ≫ forgetProperty j _)
    rw [v,Category.assoc,w]
    exact Changes.under h (forward_change R S)
  apply Joyal.Image.full_related (P := RepresentsProperty j (thetaCondition 4))
  change Related (t ≫ forgetProperty j _) ((originalMap (sectionOf backward) ≫ c) ≫ forgetProperty j _)
  rw [w,Category.assoc,v]
  exact Changes.under h (backward_change R)

end
end WeakUnits.Geometry.Localization.Wreath.Tuples
