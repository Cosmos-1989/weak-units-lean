module
public import WeakUnits.AttachmentFibreMap
public import WeakUnits.IdentifyObstruction

@[expose] public section

/-! # Extension of a comparison path as the homotopy fibre over the obstruction -/
namespace WeakUnits.Theta.Positive.PureSite
open Site Attachment Bar Bar.Diagram.Base
open Pasting (Arrow Simp Map Homotopic Contraction KanObject HEquiv SimpIso)
open Pasting.Arc (atEnd)
open Pasting.Fillers (finish)
noncomputable section
variable {n : Nat} {P : SetPre (siteCat n)}
namespace Term.Step
variable {p : Cell P} (A : Step p) {Y : Pre (siteCat n)}
    (e : Fin 2 → (space (full A.larger) Y).obj 0) (g : (space A.smaller Y).obj 1)
    (h : ∀ j, (select Y (top A.smaller)).app (e j) = atEnd g j)
    (k : SegalFibrant (system n) Y)

theorem encode_equiv : HEquiv (induced A.encode) :=
  ⟨induced A.decode,.refl _,.refl _⟩

abbrev atGlobe : Map (A.paths e g) (A.target e g h) :=
  (Interval.problem e g h).localize A.stage.globe.label

variable {A e g h} {s : (A.transports e g h).obj 0}
    (c : Contraction (finish s)) (b : (A.choicesSpace e g h).obj 0)
include k

theorem extension_fibre :
    ∃ e' : Map (A.paths e g) (fibreOfConstants (obstructionMap c b)),
      HEquiv e' ∧ e'.thenMap (Pasting.Fork.last _ _) = (A.atGlobe e g h).thenMap (inFibre c) :=
  A.stage.change_fibre (Interval.problem e g h) b A.proper k (induced A.encode)
    (inFibre c) (pathSpace_kan k s) A.encode_equiv (inFibre_equiv k c)

theorem extension_fibre_before_transport :
    ∃ e' : Map (A.paths e g)
      (fibreOfConstants (A.atNerve (Interval.problem e g h) b)),
      HEquiv e' ∧ e'.thenMap (Pasting.Fork.last _ _) = A.atGlobe e g h :=
  A.stage.change_fibre (Interval.problem e g h) b A.proper k (induced A.encode)
    (Pasting.identity _) (A.stage.target_kan _ k.injective) A.encode_equiv
    ⟨Pasting.identity _,.refl _,.refl _⟩

end Term.Step
end
end WeakUnits.Theta.Positive.PureSite
