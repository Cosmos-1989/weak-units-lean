module
public import WeakUnits.RealizationCorollary

@[expose] public section

/-! # Identification with the original set-valued comparison before localization -/

namespace WeakUnits.Theta.Direct
open Site Positive Positive.Rect
open Pasting (WeakMap HEquiv)
open Ordinary (RelFun DiagramInverses Zigzag Change)
open Tamsamani (DetectsWeak)
open Cells.Algebraic
noncomputable section
namespace Grid
open Rect.Multi (truncated model)
open Rect.Direct (models)
open Tamsamani.Recursive.Essential (tupleSets tuples_iff)
open Ordinary (DiagramSpan LocalizedInverses)
variable {F : RelFun source (spaces 4)} {G : RelFun (spaces 4) source}

open Tamsamani.Coordinates.Completion (toTam fromTam)

/-- These are equalities on the functors, including their action on
arrows and their witnesses for relative functoriality. -/
theorem original_T :
    tuples forward = (toRecursive.follow toTam).follow (writeSets 4) := rfl

theorem original_Q :
    sectionOf backward = ((readSets 4).follow fromTam).follow fromRecursive := rfl

theorem original_pair :
    (tuples forward).follow (readSets 4) = toRecursive.follow toTam ∧
    (writeSets 4).follow (sectionOf backward) = fromTam.follow fromRecursive :=
  ⟨rfl,rfl⟩

variable (R : UniversalRealization)

theorem comparison_T : Zigzag ((toRecursive.follow toTam).follow (writeSets 4)) (tuples R.functor) :=
  R.zigzag.post (toSets 4)

theorem same_section (S : UniversalRealization) :
    Zigzag (tuples R.functor) (tuples S.functor) ∧
    LocalizedInverses (tuples R.functor) (sectionOf backward) ∧
    LocalizedInverses (tuples S.functor) (sectionOf backward) :=
  ⟨(R.independent S).post (toSets 4),corollary_15_2 R.presentation,
    corollary_15_2 S.presentation⟩

theorem pair_tests {I : Ordinary.Relative.{0,0}} (A B : RelFun I source) :
    (Zigzag (A.follow R.functor) (B.follow R.functor) ↔ DiagramSpan A B) ∧
    (Zigzag (A.follow (tuples R.functor)) (B.follow (tuples R.functor)) ↔ DiagramSpan A B) :=
  ⟨(single_refinement.through R.compared).symm,diagram_test R.presentation A B⟩

end Grid
end
end WeakUnits.Theta.Direct
