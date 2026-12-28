module
public import WeakUnits.LabelledEdges
public import WeakUnits.LabelledNerve
public import WeakUnits.PreparedReflection

@[expose] public section

/-! # The spine restriction of each small full nerve is an isomorphism -/

namespace WeakUnits.Rezk.Kan.Enriched.Full
open Tamsamani Transfer
open Theta.Positive (Theory)
open Theta.Positive.Rect.Multi (diagrams)
open MG (Chain Labelled)
open Pasting (Simp Map SimpIso KanObject KanFibration TrivialFibration HEquiv)
open Classical
noncomputable section
variable {C : Theta.Cat} {M : Theta.Pre C → Prop} {m n k l : Nat}
  {I : Type} {U : I → (diagrams M).Obj}

open Basis.Line (present SegalMap Prepared)
open Theta (theta)
open Theta.Positive.Boundary (graph)
variable {S : Theta.Shape (theta 0)}

abbrev row (U : I → (diagrams M).Obj) := present (nerve U)
abbrev restriction (U : I → (diagrams M).Obj) (S : Theta.Shape (theta 0)) :
    Map ((row U).obj S) (graph (row U) S).strings := SegalMap (row U) S

theorem restriction_one (k : Nat) : Function.Injective (@(restriction U S).app k) := by
  intro x y h
  apply Labelled.by_edges
  · exact funext fun i => congrArg (fun z : (graph (row U) S).Entry k =>
      (z.vertex i).point 0) h
  exact fun j => Labelled.read (A := atDegree M k) (U := U)
    (congrArg (fun z : (graph (row U) S).Entry k => z.column j) h)

theorem restriction_onto (k : Nat) (z : (graph (row U) S).Entry k) :
    ∃ x : Diagram U S.len k, (restriction U S).app x = z := by
  let p := fun i => (z.vertex i).point 0
  have l (j) : (z.column j).point 0 = p j.castSucc :=
    congrArg (fun t : Diagram U 0 k => t.point 0) (z.left j)
  have r (j) : (z.column j).point 1 = p j.succ :=
    congrArg (fun t : Diagram U 0 k => t.point 0) (z.right j)
  have a (j) := Labelled.move (A := atDegree M k) (U := U) (z.column j)
    (p j.castSucc) (p j.succ) (l j) (r j)
  let e : MG.Route.Links (atDegree M k) (U ∘ p) := fun j => (a j).choose
  let x : Diagram U S.len k := Labelled.join p e
  refine ⟨x,Pasting.StringDiagram.Entry.ext (fun _ => Labelled.vertex_ext rfl) fun j => ?_⟩
  exact Labelled.segment_ext (l j).symm (r j).symm
    (HEq.trans (heq_of_eq (Labelled.edge_join (A := atDegree M k) (U := U) p e j))
      (a j).choose_spec)

theorem spinal (U : I → (diagrams M).Obj) (S : Theta.Shape (theta 0)) :
    TrivialFibration (restriction U S) :=
  TrivialFibration.of_bijective restriction_one restriction_onto

end
end WeakUnits.Rezk.Kan.Enriched.Full
