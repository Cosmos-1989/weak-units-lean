module
public import WeakUnits.UniversalSetLabels

@[expose] public section

/-! # Labels, weak equivalences and common refinements in Corollary 15.2 -/

namespace WeakUnits.Tamsamani.Named
open Ordinary (RelFun DiagramInverses Zigzag DiagramSpan)
open Cells.Algebraic (source)
open Recursive.Essential (tupleSets)

def Comparison (F : RelFun source (tupleSets.{0} 4)) (G : RelFun (tupleSets.{0} 4) source) :=
  Labelled F ∧ DetectsWeak F ∧ DetectsWeak G ∧ DiagramInverses F G ∧
  ∀ (I : Ordinary.Relative.{0,0}),
    (∀ A B : RelFun I source, Zigzag (A.follow F) (B.follow F) ↔ DiagramSpan A B) ∧
    (∀ X Y : RelFun I (tupleSets.{0} 4), Zigzag X Y ↔ DiagramSpan (X.follow G) (Y.follow G)) ∧
    ∀ (X : RelFun I (tupleSets.{0} 4)) (A : RelFun I source),
      Zigzag X (A.follow F) ↔ DiagramSpan A (X.follow G)

open Theta.Direct (Presentation spaces UniversalRealization backward)
open Theta.Direct.Grid (tuples sectionOf detects_both tuple_diagrams)

theorem comparison {F : RelFun source (spaces 4)} {G : RelFun (spaces 4) source}
    (h : Presentation F G) : Comparison (tuples F) (sectionOf G) := by
  have d := tuple_diagrams h
  have w : Ordinary.SingleRefinement source := @Cells.Algebraic.single_refinement
  refine ⟨to_discrete F h.1,(detects_both h).1,(detects_both h).2,d,fun _ =>
    ⟨fun _ _ => (w.through d).symm,fun X Y => ⟨fun t => w (t.post _),?_⟩,
      fun X => (w.represent d X).2⟩⟩
  intro t
  exact .join (d.2.pre X) (.join (t.zigzag.post (tuples F)) (.rev (d.2.pre Y)))

theorem universal (R : UniversalRealization) :
    Comparison (tuples R.functor) (sectionOf backward) :=
  comparison R.presentation

/-- The strict functor carries a strictly natural label for every
original cell. Every comparison of diagrams can be tested using a
single common refinement in the strict source. -/
theorem labelled_corollary :
    ∃ (F : RelFun source (tupleSets.{0} 4)) (G : RelFun (tupleSets.{0} 4) source),
      Comparison F G :=
  ⟨_,_,comparison Theta.Direct.original⟩

end WeakUnits.Tamsamani.Named
