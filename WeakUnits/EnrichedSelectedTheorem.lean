module
public import WeakUnits.EnrichedSelectedTarget
public import WeakUnits.EnrichedQuasiUnits
public import WeakUnits.Representation

@[expose] public section

/-! # Representation by one selected strict model, with its homs realized recursively -/
namespace WeakUnits.Cells.Native.Enrichment.Reconstruction.Selection
open Theta Theta.Site Theta.Strings Theta.Positive
open Rewriting.Construction (Representative)
open Cells.Native.Globular (Model Arrow Display selected recursive)
open Realization (Pointwise)
open Outer (CompleteSegal)
open Rect.Multi (Top)
open Theta.Direct (Interval)
open Extraction (enriched)
noncomputable section
variable {X : Pre (theta 4)} (c : CompleteSegal X) (t : Top X)
open Actions (precompose postcompose)

/-- All data refer to the enrichment read from the specified cell sets. -/
structure Realizes : Prop where
  admissible : (FourNerve.tower (Representative.build c.fibrant t).model).Recursive
  units : ∀ x, ∃ p : Vertex ((input c t).hom x x),
    Weak (input c t).op p ∧
    (∀ y, Interval (precompose (input c t).op p y) (Transform.id _)) ∧
    ∀ y, Interval (postcompose (input c t).op p y) (Transform.id _)
  assembly : (into (strict c t)).seq (out (strict c t)) = Arrow.id _ ∧
    (out (strict c t)).seq (into (strict c t)) = Arrow.id _
  density : Outer.DK.Dense (C := theta 3) (X := (stages c t).obj) (Stages.point (input c t))
  homs : ∀ x y, Pointwise (Stages.compare (input c t) x y)
  realization : ∃ j : Transform ((strict c t).val.real .unit) X, ∃ f g, Represents c t j f g

theorem realizes : Realizes c t := by
  refine ⟨(strict c t).property,?_,⟨into_out _,out_into _⟩,Stages.covers _,
    Stages.equivalence _,?_⟩
  · intro x
    obtain ⟨p,a⟩ := (input c t).units x
    exact ⟨p,a,(Actions.quasi_unit _ p).mp a⟩
  obtain ⟨j,e⟩ := Globular.selected_comparison c t
  exact ⟨j,represents c t j e⟩

theorem theorem_1_1 :
    let V := Representative.build c.fibrant t
    V.Represents c.complete ∧ V.labels.Covers ∧ Realizes c t :=
  let V := Representative.build c.fibrant t
  ⟨V.represents_target c.complete,V.covers,realizes c t⟩

end
end WeakUnits.Cells.Native.Enrichment.Reconstruction.Selection
