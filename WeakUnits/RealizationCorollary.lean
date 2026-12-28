module
public import WeakUnits.GridBridge
public import WeakUnits.UniversalPresentation

@[expose] public section

/-! # Corollary 15.2 using the given pair of labelled realization and section -/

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

def tuples (F : RelFun source (spaces 4)) : RelFun source (tupleSets.{0} 4) :=
  F.follow (toSets 4)

def sectionOf (G : RelFun (spaces 4) source) : RelFun (tupleSets.{0} 4) source :=
  (fromSets 4).follow G

theorem tuple_diagrams (h : Presentation F G) : DiagramInverses (tuples F) (sectionOf G) :=
  h.2.2.2.1.comp (theta_sets 4).diagrams

theorem detects_both (h : Presentation F G) :
    DetectsWeak (tuples F) ∧ DetectsWeak (sectionOf G) :=
  ⟨fun f => ((theta_sets 4).detects (F.map f)).trans (h.2.1 f),
    fun f => (h.2.2.1 _).trans ((theta_sets 4).reflects f)⟩

theorem corollary_15_2 (h : Presentation F G) :
    LocalizedInverses (tuples F) (sectionOf G) :=
  (tuple_diagrams h).localize_both laws (Tamsamani.tuple_laws 4) ids (Tamsamani.tuple_ids 4)

theorem diagram_test (h : Presentation F G) {I : Ordinary.Relative.{0,0}}
    (A B : RelFun I source) :
    Zigzag (A.follow (tuples F)) (B.follow (tuples F)) ↔ DiagramSpan A B :=
  (single_refinement.through (tuple_diagrams h)).symm

/-- The two routes from the fixed realization to a complete grid are
related by global natural weak equivalences. -/
theorem grid_triangle (F : RelFun source (spaces 4)) :
    Zigzag (F.follow (restrictGrid 4)) ((tuples F).follow (completeGrid 4)) :=
  (proposition_15_1 4).counit.pre (F.follow (restrictGrid 4))

theorem theta_triangle (F : RelFun source (spaces 4)) :
    Zigzag F ((tuples F).follow (fromSets 4)) :=
  (theta_sets 4).unit.pre F

theorem section_triangle (G : RelFun (spaces 4) source) :
    Zigzag G ((toSets 4).follow (sectionOf G)) :=
  (theta_sets 4).unit.post G

end Grid
end
end WeakUnits.Theta.Direct
