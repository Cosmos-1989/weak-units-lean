module
public import Geometry.TwoCommonTargets

@[expose] public section

/-! # Corollary 15.2 under the two discrete nerves and in either full subcategory -/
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
variable {X Y : SSet.{1}} {i : original (allTheta 4) ⟶ X}
    {j : original (allComplete 4) ⟶ Y}

theorem corollary_15_2 (R : UniversalRealization) :
    let T := stages 4
    let F := forward T R
    let G := reverse T
    Results F G ∧ Independent F G ∧ Categories.Pair F G ∧
    F = (viaGrid R).follow T.components ∧
    Zigzag G (T.realize.follow ((Multi.toTheta 4).follow Sites.chooseIntrinsic)) ∧
    ∀ {I : Relative.{0,0}} (A B : RelFun I Algebraic.source),
      Ordinary.DiagramSpan A B ↔ Zigzag (A.follow F) (B.follow F) := by
  intro T F G
  have e := pair T R
  exact ⟨e,e.any,e.ordinary,through_components T R,through_completion T,
    fun _ _ => Algebraic.single_refinement.through e.diagrams⟩

/-- The two ambient localizations are arbitrary and independent.
Both horizontal equivalences preserve both units. Varying the marked
realization does not require a new pair of units. -/
theorem simultaneous (R : UniversalRealization)
    (a : IsLocalization (marked (allTheta 4)) i)
    (b : IsLocalization (marked (allComplete 4)) j) :
    let T := stages 4
    let W := Tuples.commonTheta i
    let V := targetOf j (gridCondition 4)
    ∃ (c : original Algebraic.source ⟶ W) (s : original T.relative ⟶ W)
      (d : original Algebraic.source ⟶ V) (t : original T.relative ⟶ V)
      (p : W ⟶ V) (q : V ⟶ W),
      c ≫ forgetProperty i (thetaCondition 4) = originalMap (ambientOf R.functor) ≫ i ∧
      s ≫ forgetProperty i (thetaCondition 4) = originalMap (onTheta T) ≫ i ∧
      d ≫ forgetProperty j (gridCondition 4) = originalMap (completeGridOf R) ≫ j ∧
      t ≫ forgetProperty j (gridCondition 4) = originalMap (onGrid T) ≫ j ∧
      SimplicialHo.Pair p q ∧ Related (c ≫ p) d ∧ Related (s ≫ p) t ∧
      Related (d ≫ q) c ∧ Related (t ≫ q) s ∧
      ∀ S : UniversalRealization, OverTarget (forward T S) (reverse T) c s ∧
        OverTarget (forward T S) (reverse T) d t := by
  intro T W V
  obtain ⟨c,s,u,v,l⟩ := common_theta T R a
  obtain ⟨d,t,w,z,r⟩ := common_grid T R b
  obtain ⟨p,q,e,f,g,h,k⟩ := both_targets (l R) (r R)
  exact ⟨c,s,d,t,p,q,u,v,w,z,e,f,g,h,k,fun S => ⟨l S,r S⟩⟩

end
end WeakUnits.Geometry.Localization.Wreath.Successive
