module
public import WeakUnits.PureIntermediatePaths
public import WeakUnits.ObstructionChoices
public import WeakUnits.TransportedLoops

@[expose] public section

/-! # The obstruction over the starting fibre for an actual intermediate path -/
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
open Attachment.Stage.Intermediate

variable {A e g h} {s t : (A.transports e g h).obj 0}
    (c : Contraction (finish s)) (b : (A.intermediatePaths e g h).obj 0)

def measured := (seen b).thenMap (inFibre c)

theorem measured_eq :
    measured c b = obstructionMap c ((A.pathIso e g h).to.app b) := rfl

include k

theorem measured_fibre :
    ∃ e' : Map (A.paths e g) (fibreOfConstants (measured c b)),
      HEquiv e' ∧ e'.thenMap (Pasting.Fork.last _ _) = (A.atGlobe e g h).thenMap (inFibre c) :=
  extension_fibre k c ((A.pathIso e g h).to.app b)

theorem measured_test : A.CanExtend e g ↔ Vanishes (measured c b) :=
  extension_iff k c ((A.pathIso e g h).to.app b)

theorem measured_transport (d : Contraction (finish t)) :
    ∃ f : Map (pathSpace s) (pathSpace t), HEquiv f ∧
      Homotopic ((inFibre c).thenMap f) (inFibre d) ∧
      (∀ g, Homotopic ((inFibre c).thenMap g) (inFibre d) → Homotopic f g) ∧
      ∀ b b', Homotopic ((measured c b).thenMap f) (measured d b') := by
  obtain ⟨f,z,m,w,j⟩ := change_transport k c d
  exact ⟨f,z,m,w,fun u v => j ((A.pathIso e g h).to.app u) ((A.pathIso e g h).to.app v)⟩

end Term.Step
end
end WeakUnits.Theta.Positive.PureSite
