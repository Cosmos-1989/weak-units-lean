module
public import WeakUnits.PureLocalExcision
public import WeakUnits.IntermediateTransport

@[expose] public section

/-! # The transported obstruction calculated on the ordinary attaching pair -/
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

abbrev localPaths := A.pairChoices (Interval.problem e g h)

theorem local_paths_acyclic (k : SegalFibrant (system n) Y) :
    Pasting.Fillers.Acyclic (A.localPaths e g h) :=
  Stage.Intermediate.acyclic A.local_proper k _

noncomputable def pathComparison :
    SimpIso (A.intermediatePaths e g h) (A.localPaths e g h) :=
  A.pairChoiceIso (Interval.problem e g h)

variable {A e g h} {s : (A.transports e g h).obj 0}
    (c : Contraction (finish s)) (v : (A.localPaths e g h).obj 0)

noncomputable def onPair :=
  (A.fromPair (Interval.problem e g h) v).thenMap (inFibre c)

theorem onPair_eq : onPair c v = measured c ((A.pathComparison e g h).inv.app v) :=
  congrArg (fun q => Map.thenMap q (inFibre c)) (A.fromPair_inverse _ v)

include k

theorem local_fibre :
    ∃ u : Map (A.paths e g) (fibreOfConstants (onPair c v)),
      HEquiv u ∧ u.thenMap (Pasting.Fork.last _ _) = (A.atGlobe e g h).thenMap (inFibre c) := by
  rw [onPair_eq]
  exact measured_fibre k c _

theorem pair_test : A.CanExtend e g ↔ Vanishes (onPair c v) := by
  rw [onPair_eq]
  exact measured_test k c _

end Term.Step
end
end WeakUnits.Theta.Positive.PureSite
