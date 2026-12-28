module
public import WeakUnits.LabelledSegments
public import WeakUnits.LabelledSpines
public import WeakUnits.DiscreteKanFibres

@[expose] public section

/-! # Presheaf mapping complexes as the exact arrow fibres over a pair of labels -/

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


def boundary (U : I → (diagrams M).Obj) : Map (arr (row U)) (discrete (I × I)) where
  app x := (x.point 0,x.point 1)
  natural _ _ := rfl

def segmentMap (U : I → (diagrams M).Obj) (a b : I) :
    Map ((U a).val.maps (U b).val) ((boundary U).fibre (a,b)) where
  app {k} f := ⟨Labelled.segment (A := atDegree M k) (U := U) (a := a) (b := b) f,rfl⟩
  natural {k l} s f := by
    refine Subtype.ext (Labelled.segment_ext rfl rfl ?_)
    let F := operator M (Coordinates.simplex s)
    have r := congrArg F.map (Labelled.value (A := atDegree M l) (U := U) (a := a) (b := b) f)
    exact (heq_of_eq (Labelled.value (A := atDegree M k) (U := U) (a := a) (b := b)
      (F.map (a := U a) (b := U b) f))).trans (heq_of_eq r.symm)

theorem seg_inj (a b : I) (k : Nat) : Function.Injective (@(segmentMap U a b).app k) :=
  fun _ _ e => Labelled.determine (A := atDegree M k) (U := U) (a := a) (b := b)
    (congrArg Subtype.val e)

theorem seg_surj (a b : I) (k : Nat) (z : ((boundary U).fibre (a,b)).obj k) :
    ∃ t, (segmentMap U a b).app t = z := by
  have s : z.val.point 0 = a := congrArg Prod.fst z.property
  have t : z.val.point 1 = b := congrArg Prod.snd z.property
  obtain ⟨f,e⟩ := Labelled.move (A := atDegree M k) (U := U) z.val a b s t
  exact ⟨f,Subtype.ext (Labelled.segment_ext s.symm t.symm
    ((heq_of_eq (Labelled.value (A := atDegree M k) (U := U) (a := a) (b := b) f)).trans e))⟩

def fibreIso (U : I → (diagrams M).Obj) (a b : I) :
    SimpIso ((U a).val.maps (U b).val) ((boundary U).fibre (a,b)) where
  to := segmentMap U a b
  inv := {
    app := fun z => (seg_surj a b _ z).choose
    natural := fun s z => seg_inj a b _ ((seg_surj a b _ _).choose_spec.trans
      (((congrArg (((boundary U).fibre (a,b)).act s) (seg_surj a b _ z).choose_spec).symm).trans
        ((segmentMap U a b).natural s _).symm)) }
  left _ := seg_inj a b _ (seg_surj a b _ _).choose_spec
  right z := (seg_surj a b _ z).choose_spec

end
end WeakUnits.Rezk.Kan.Enriched.Full
