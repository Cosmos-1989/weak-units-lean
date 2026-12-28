module
public import WeakUnits.LabelledMappingFibre

@[expose] public section

/-! # The unreplaced full nerve of fibrant diagrams satisfies the four preparation conditions -/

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


open Theta.Positive.Outer (ob dom arr)
open Theta.Positive.Unital.Change (tips corners)
open Pasting (discrete)


theorem over_discrete {X Y : Simp} {D : Type} (u : Map Y (discrete D))
    (h : ∀ k, Function.Injective (@u.app k)) (p : Map X Y) (v : KanObject X) :
    KanFibration p := by
  intro Z A B j w a b e
  have q : a.post (p.thenMap u) = (b.post u).restr j :=
    congrArg (fun r => Pasting.PartialMap.post r u) e
  obtain ⟨t,r,d⟩ := v.to_discrete _ j w a (b.post u) q
  exact ⟨t,r,Pasting.PartialMap.ext fun x l => h _ (Pasting.val_eq d x l)⟩

def label (U : I → (diagrams M).Obj) : Map (ob (row U)) (discrete I) :=
  ⟨fun x => x.point 0,fun _ _ => rfl⟩

theorem vertex_one (k : Nat) : Function.Injective (@(label U).app k) :=
  fun _ _ => Labelled.vertex_ext

theorem objects_kan (U : I → (diagrams M).Obj) : KanObject (ob (row U)) := by
  have e : TrivialFibration (label U) :=
    TrivialFibration.of_bijective vertex_one (fun k i =>
      ⟨Labelled.pointChain (atDegree M k) U i 0,rfl⟩)
  intro Z A B
  exact KanFibration.domain (TrivialFibration.kan e) (Pasting.discrete_kan I)

theorem arrows_kan (P : Theory M) (U : I → (diagrams M).Obj) : KanObject (arr (row U)) :=
  (boundary U).kan_of_fibres fun d =>
    KanFibration.domain (TrivialFibration.kan (fibreIso U d.1 d.2).symm.trivial)
      (Theta.Positive.Entire.mapping_kan _ (P.fibrant (U d.2).property))

theorem source_kan (P : Theory M) (U : I → (diagrams M).Obj) : KanFibration (dom (row U)) :=
  over_discrete (label U) vertex_one _ (arrows_kan P U)

theorem level_kan (P : Theory M) (U : I → (diagrams M).Obj) (S : Theta.Shape (theta 0)) :
    KanObject ((row U).obj S) :=
  KanFibration.domain (TrivialFibration.kan (spinal U S)) (Pasting.StringDiagram.kan (P := graph (row U) S)
    (objects_kan U) (fun _ => source_kan P U))

def labels (U : I → (diagrams M).Obj) (S : Theta.Shape (theta 0)) :
    Map (corners (row U) S) (discrete (Fin (S.len+1) → I)) :=
  ⟨fun x i => (label U).app (x i),fun _ _ => rfl⟩

theorem prepared (P : Theory M) (U : I → (diagrams M).Obj) : Prepared (row U) where
  kan := level_kan P U
  vertices S := over_discrete (labels U S)
    (fun k _ _ h => funext fun i => vertex_one k (congrFun h i)) _ (level_kan P U S)
  source := source_kan P U
  segal S := HEquiv.of_trivial (spinal U S)

end
end WeakUnits.Rezk.Kan.Enriched.Full
