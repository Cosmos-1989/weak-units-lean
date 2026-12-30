module
public import Geometry.IteratedWreathImages

@[expose] public section

/-! # Corollary 15.2 with the source, realization and recursive Tamsamani category fixed -/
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

def forward := (tuples R.functor).follow (nest T)
def reverse := (flatten T).follow (sectionOf backward)

def viaGrid := (R.functor.follow (present 4)).follow (Multi.fromTheta 4)

theorem through_components :
    forward T R = (viaGrid R).follow T.components :=
  congrArg (fun a => R.functor.follow a) (with_components T)

theorem through_completion :
    Zigzag (reverse T) (T.realize.follow ((Multi.toTheta 4).follow Sites.chooseIntrinsic)) :=
  (with_reflection T).post Sites.chooseIntrinsic

set_option maxHeartbeats 600000 in
theorem pair : Results (forward T R) (reverse T) := by
  have a := Tuples.corollary_15_2 R
  have b := nest_results T
  exact results (Multi.comp_detects a.detects b.detects)
    (Multi.comp_detects b.reflects a.reflects)
    (a.diagrams.comp b.diagrams) Algebraic.laws T.laws Algebraic.ids T.identities

theorem variation (S : UniversalRealization) :
    Zigzag (forward T R) (forward T S) :=
  (R.zigzag.rev.join S.zigzag).post (ofWreath T)

theorem forward_triangle (S : UniversalRealization) :
    Zigzag (viaGrid R) ((forward T S).follow T.realize) := by
  rw [through_components]
  exact (((R.zigzag.rev.join S.zigzag).post (present 4)).post (Multi.fromTheta 4)).join
    (T.inverses.2.pre (viaGrid S))

end
end WeakUnits.Geometry.Localization.Wreath.Successive
