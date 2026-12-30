module
public import Geometry.IteratedTupleEquations

@[expose] public section

/-! # All five labellings on the recursive Tamsamani representative -/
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

open Ordinary (DiagramSpan)
open Tamsamani.Named (Labelling SetAction)

theorem labelled :
    Tamsamani.Named.Comparison ((forward T R).follow (flatten T)) (sectionOf backward) := by
  rw [flatten_forward]
  exact (Tuples.labelled R).discrete

theorem actual_labels :
    ∃ l : ∀ A : Algebraic.source.Obj,
      Labelling A.val ((flatten T).obj ((forward T R).obj A)).val,
    ∀ {A B : Algebraic.source.Obj} (f : Algebraic.source.Hom A B),
      SetAction (l A) (l B) f.val ((flatten T).map ((forward T R).map f)) :=
  (labelled T R).1

variable {I : Relative.{0,0}}

/-- The comparison can always be made by one strict span, including
diagrams with prescribed weak arrows in the indexing category. -/
theorem spans (X Y : RelFun I T.relative) :
    Zigzag X Y ↔ DiagramSpan (X.follow (reverse T)) (Y.follow (reverse T)) := by
  have e := (pair T standard).diagrams
  refine ⟨fun h => Algebraic.single_refinement (h.post _),fun h => ?_⟩
  exact .join (e.2.pre X) (.join (h.zigzag.post (forward T standard)) (.rev (e.2.pre Y)))

theorem represents (X : RelFun I T.relative) (A : RelFun I Algebraic.source) :
    Zigzag X (A.follow (forward T R)) ↔ DiagramSpan A (X.follow (reverse T)) :=
  (Algebraic.single_refinement.represent (pair T R).diagrams X).2 A

end
end WeakUnits.Geometry.Localization.Wreath.Successive
