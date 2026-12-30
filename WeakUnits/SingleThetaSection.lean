module
public import WeakUnits.PathSpanResolutions
public import WeakUnits.ThetaPresentation

@[expose] public section

/-! # One natural span for the section over the entire category of complete theta models -/
namespace WeakUnits.Theta.Direct
open Positive
open Ordinary (Relative RelFun Change Zigzag)
open Tamsamani (DetectsWeak)
open Cells.Algebraic
noncomputable section
universe i j
variable {n : Nat}
def modelTheory (n : Nat) : Theory (C := theta n) Models :=
  (Theory.truncated n).change (fun X => (models_iff X).symm)

theorem model_spans {I : Relative.{i,j}} (A B : RelFun I (spaces n)) :
    Zigzag A B ↔ ∃ H : RelFun I (spaces n), Nonempty (Change H A) ∧ Nonempty (Change H B) :=
  CommonSpan.zigzag (modelTheory n) (A := A) (B := B)

theorem section_span :
    ∃ H : RelFun (spaces 4) (spaces 4), Nonempty (Change H (backward.follow forward)) ∧
      Nonempty (Change H (.identity (spaces 4))) :=
  (model_spans _ _).mp (.rev diagrams.2)

theorem trivial_spans {I : Relative.{i,j}} (A B : RelFun I (spaces n)) :
    Zigzag A B ↔ ∃ (H : RelFun I (spaces n)) (p : Change H A) (q : Change H B),
      (∀ X t, Pasting.TrivialFibration ((p.val X).val t)) ∧
        ∀ X t, Pasting.TrivialFibration ((q.val X).val t) :=
  CommonSpan.zigzag_trivial (modelTheory n) (A := A) (B := B)

theorem lemma_13_1 : ∃ (F : RelFun source (spaces 4)) (Q : RelFun (spaces 4) source),
    Labelled F ∧ DetectsWeak F ∧ DetectsWeak Q ∧ ∃ (H : RelFun (spaces 4) (spaces 4))
      (p : Ordinary.Change H (Q.follow F)) (q : Ordinary.Change H (.identity (spaces 4))),
      (∀ X t, Pasting.TrivialFibration ((p.val X).val t)) ∧ ∀ X t, Pasting.TrivialFibration ((q.val X).val t) :=
  ⟨forward,backward,labelled_forward,detects.1,detects.2,
    (trivial_spans _ _).mp (.rev diagrams.2)⟩

end
end WeakUnits.Theta.Direct
