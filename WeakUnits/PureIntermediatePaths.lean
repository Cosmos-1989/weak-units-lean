module
public import WeakUnits.IntermediateFibreSpan
public import WeakUnits.PureHomotopyFibre

@[expose] public section

/-! # Choices of an intermediate path and evaluation on the indicated globe -/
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

abbrev intermediatePaths := Stage.Intermediate.choices A.stage (Interval.problem e g h)

theorem all_intermediate (k : SegalFibrant (system n) Y) :
    Pasting.Fillers.Acyclic (A.intermediatePaths e g h) :=
  Stage.Intermediate.acyclic A.proper k _

noncomputable def pathIso :
    SimpIso (A.intermediatePaths e g h) (A.choicesSpace e g h) :=
  Stage.Intermediate.iso A.stage (Interval.problem e g h)

variable {A e g h} (b : (A.intermediatePaths e g h).obj 0)

def seen : Map (nerve (presentations p)) (A.target e g h) :=
  (induced A.encode).thenMap (Stage.Intermediate.obstruction b)

theorem seen_value {m : Nat} (q : Bar.String (presentations p) m)
    (t : (Pasting.simplex 1).obj m) :
    Problem.read ((seen b).app q) t (Arrow.ident _) =
      valueAt b t (Arrow.drop _) (chart A.stage ((siteCat n).unit (peak n)) (q.post A.encode)) :=
  obstruction_value b _ t

theorem seen_eq :
    seen b = A.atNerve (Interval.problem e g h) ((A.pathIso e g h).to.app b) := rfl

theorem before_transport (k : SegalFibrant (system n) Y) :
    ∃ e' : Map (A.paths e g) (fibreOfConstants (seen b)),
      HEquiv e' ∧ e'.thenMap (Pasting.Fork.last _ _) = A.atGlobe e g h :=
  extension_fibre_before_transport k ((A.pathIso e g h).to.app b)

end Term.Step
end
end WeakUnits.Theta.Positive.PureSite
