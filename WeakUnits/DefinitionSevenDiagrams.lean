module
public import WeakUnits.DefinitionSevenRealization

@[expose] public section

/-! # All small relative diagrams admit a strict representative and a common DK refinement -/
namespace WeakUnits.Cells.DefinitionSeven
open Ordinary (Relative RelFun DiagramInverses)
open Native.FourNerve
open Recursive
noncomputable section
open Theta.Direct (spaces space_laws space_ids)
open Tamsamani (DetectsWeak)
open Theta.Positive
open Theta Theta.Site Theta.Positive.Rect
open Ordinary (SingleRefinement DiagramSpan Zigzag)

theorem refinement : SingleRefinement source :=
  Algebraic.single_refinement.retract to_from

variable {I : Relative.{0,0}}

theorem span_iff (A B : RelFun I source) :
    DiagramSpan A B ↔ Zigzag (A.follow realize) (B.follow realize) :=
  refinement.through inverse

theorem diagram (X : RelFun I (spaces 4)) :
    Zigzag X ((X.follow choose).follow realize) ∧
    ∀ A : RelFun I source,
      Zigzag X (A.follow realize) ↔ DiagramSpan A (X.follow choose) :=
  refinement.represent inverse X

theorem realized_retraction :
    ∃ (p : ∀ X, (spaces 4).Hom (realize.obj (choose.obj X)) X)
      (q : ∀ X, (spaces 4).Hom X (realize.obj (choose.obj X))),
      (∀ X, (spaces 4).weak (p X) ∧ (spaces 4).weak (q X)) ∧
      (∀ X, Theta.Direct.Interval ((p X).thenMap (q X)) (Transform.id _) ∧
        Theta.Direct.Interval ((q X).thenMap (p X)) (Transform.id _)) ∧
      ∀ {X Y} (f : (spaces 4).Hom X Y),
        Theta.Direct.Interval ((realize.map (choose.map f)).thenMap (p Y)) ((p X).thenMap f) ∧
        Theta.Direct.Interval (f.thenMap (q Y)) ((q X).thenMap (realize.map (choose.map f))) :=
  Theta.Direct.original.2.2.2.2.2

end
end WeakUnits.Cells.DefinitionSeven
