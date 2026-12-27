module
public import WeakUnits.ResolutionPaths
public import WeakUnits.TransportedObstruction
public import WeakUnits.PathDegrees

@[expose] public section

/-! # The obstruction with both endpoints specified in the starting fibre -/

namespace WeakUnits.Theta.Positive.PureSite
open Site Attachment Bar Bar.Diagram.Base
open Pasting (Arrow Simp Map Homotopic Contraction KanObject HEquiv SimpIso)
open Pasting.Arc (atEnd fibre)
open Pasting.Fillers (Acyclic Level between between_kan finish terminate basepoint)
noncomputable section
variable {n : Nat} {P : SetPre (siteCat n)}

namespace Term.Step
variable {p : Cell P} (A : Step p) {Y : Pre (siteCat n)}
    (e : Fin 2 → (space (full A.larger) Y).obj 0) (g : (space A.smaller Y).obj 1)
    (h : ∀ j, (select Y (top A.smaller)).app (e j) = atEnd g j)
    (k : SegalFibrant (system n) Y)

abbrev projection (A : Step p) (Y : Pre (siteCat n)) :=
  evaluate Y (Attachment.cut A.smaller A.topCell)

abbrev endpoint (j : Fin 2) :=
  Pasting.Fillers.Moving.mark (A.projection Y) (Interval.edge g A.topCell)
    (Interval.ends e A.topCell) (Interval.sides e g h A.topCell) j

/-- All ways of carrying the final cell back along the given boundary
edge. The initial cell of this lift is free. -/
abbrev transports :=
  Pasting.Fillers.Moving.fixed (A.projection Y) (Interval.edge g A.topCell) (A.endpoint e g h 1)

abbrev initial : Map (A.transports e g h) (A.fibreAtStart g) :=
  Pasting.Fillers.Moving.start (A.projection Y) (Interval.edge g A.topCell) (A.endpoint e g h 1)

def identify : SimpIso (A.target e g h)
    (fibre (A.initial e g h) (A.endpoint e g h 0)).toSimp := by
  rw [target_eq]
  exact Pasting.Fillers.Moving.iso _ _ _ _

variable {A e g h} (s : (A.transports e g h).obj 0)

/-- Both endpoints in the starting fibre, after the chosen transport. -/
abbrev pathSpace := between ((A.initial e g h).app s) (A.endpoint e g h 0)

variable {s} (c : Contraction (finish s))

def inFibre : Map (A.target e g h) (pathSpace s) :=
  (A.identify e g h).to.thenMap (Pasting.Fillers.ResolutionPaths.pathMap (A.initial e g h) c _)

def obstructionMap (b : (A.choicesSpace e g h).obj 0) :
    Map (nerve (Term.presentations p)) (pathSpace s) :=
  (A.atNerve (Interval.problem e g h) b).thenMap (inFibre c)

include k

variable (A e g h) in
theorem all_transports : Acyclic (A.transports e g h) :=
  Pasting.Fillers.Moving.fixed_acyclic _ _ _ (evaluate_fib k.injective _)

variable (A g) in
theorem fibre_kan : KanObject (A.fibreAtStart g) :=
  Pasting.Over.kan _ (evaluate_fib k.injective _) _

variable (s) in
theorem pathSpace_kan : KanObject (pathSpace s) :=
  between_kan (A.fibre_kan g k) _ _

theorem inFibre_equiv : HEquiv (inFibre c) :=
  (HEquiv.of_iso (A.identify e g h)).comp
    (Pasting.Fillers.ResolutionPaths.equivalence _ c _ (A.all_transports e g h k)
      (Pasting.Fillers.Moving.start_kan _ _ _ (evaluate_fib k.injective _)) (A.fibre_kan g k))

end Term.Step
end
end WeakUnits.Theta.Positive.PureSite
