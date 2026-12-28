module
public import WeakUnits.EnrichedCompletion
public import WeakUnits.LocalizedPoints
public import WeakUnits.PresentationExtension
public import WeakUnits.StrictUnderSpace

@[expose] public section

/-! # The comparison on mapping complexes agrees strictly with ordinary maps -/

namespace WeakUnits.Rezk.Kan.Enriched
open Tamsamani Transfer
open Theta.Positive (Theory)
open Theta.Positive.Rect.Multi (diagrams)
open MG (Chain Labelled)
open Pasting (Simp Map SimpIso KanObject KanFibration TrivialFibration HEquiv)
open Classical
noncomputable section
variable {C : Theta.Cat} {M : Theta.Pre C → Prop} {m n k l : Nat}
  {I : Type} {U : I → (diagrams M).Obj}

open MG (fixedHom onArrows)
variable {X Y : (diagrams M).Obj}

open Theta.Positive.Parameters (const atVertex)
open Theta.Positive (Theory.model_ids)

abbrev via (M : Theta.Pre C → Prop) := (liftOrdinary M).comp (CSS.unit (strings M))

def plain (X Y : (diagrams M).Obj) :
    Hom (Tamsamani.Zero.pointwise ((diagrams M).Hom X Y)) (asSpace (X.val.maps Y.val)) :=
  ⟨fun {_ k} f => const (Pasting.simplex k) f,fun _ _ _ => rfl⟩

theorem plain_mono (X Y : (diagrams M).Obj) : Mono (plain X Y) := by
  intro p k x y e
  exact congrArg (fun t : (X.val.maps Y.val).obj k =>
    atVertex (K := Pasting.simplex k) (X := X.val) (Y := Y.val) (Pasting.Arrow.pick 0) t) e

theorem comparison_points (h : MG.Presents (via M)) (X Y : (diagrams M).Obj) :
    (plain X Y).comp (realizeMaps X Y) =
      (MG.localizedPoints (Theory.model_ids M) X Y).comp
        (MG.atObjects (Theory.model_ids M) h X Y) := by
  apply Hom.ext
  intro p k f
  apply Subtype.ext
  symm
  refine (app_eq (MG.comparison_square (Theory.model_ids M) h)
    (p := MG.edge) (k := k) (MG.segment (A := diagrams M) f)).trans ?_
  exact congrArg ((CSS.unit (strings M)).app (p := MG.edge) (k := k))
    (MG.segment_natural (Theta.Positive.Parameters.enter M (Pasting.simplex k)) f 0)

theorem objects (P : Theory M) (t : MG.Object (CSS.completion (strings M))) :
    ∃ X : (diagrams M).Obj, cls _ (atObject X) = cls _ t := by
  obtain ⟨x,e⟩ := every_object P (cls _ t)
  induction x using Quotient.inductionOn with
  | _ x =>
    exact ⟨x.point 0,(congrArg (fun a => cls _ ((CSS.unit (strings M)).app
      (p := MG.obj) (k := 0) a)) (MG.chain_at_zero x)).trans e⟩

end
end WeakUnits.Rezk.Kan.Enriched
