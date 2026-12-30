module
public import WeakUnits.ColimitBoundaryPaths

@[expose] public section

/-! # Transport of the final endpoint into the starting fibre for local data -/
namespace WeakUnits.Theta.Positive.PureSite
open Site Attachment Bar Bar.Diagram.Base
open Pasting (Arrow Simp Map Homotopic Contraction KanObject HEquiv SimpIso)
open Pasting.Arc (atEnd)
open Pasting.Fillers (finish Acyclic Level between between_kan terminate basepoint)
open Pasting.Fillers.Moving (side)
noncomputable section
variable {n : Nat} {P : SetPre (siteCat n)}
namespace Term.Colimit
variable {p : Cell P} (A : Step p) {Y : Pre (siteCat n)}
    (e : Fin 2 → (space (full A.collected) Y).obj 0) (g : (space A.boundaryPart Y).obj 1)
    (h : ∀ j, (select Y (top A.boundaryPart)).app (e j) = atEnd g j)
    (k : SegalFibrant (system n) Y)

abbrev endpoint (j : Fin 2) :=
  Pasting.Fillers.Moving.mark (projection A Y) (Interval.edge g A.tip)
    (Interval.ends e A.tip) (Interval.sides e g h A.tip) j

abbrev transports :=
  Pasting.Fillers.Moving.fixed (projection A Y) (Interval.edge g A.tip) (endpoint A e g h 1)

abbrev initial : Map (transports A e g h) (start A g) :=
  Pasting.Fillers.Moving.start (projection A Y) (Interval.edge g A.tip) (endpoint A e g h 1)

def identify : SimpIso (lifts A e g h)
    (Pasting.Arc.fibre (initial A e g h) (endpoint A e g h 0)).toSimp := by
  rw [lifts_eq]
  exact Pasting.Fillers.Moving.iso _ _ _ _

variable {A e g h} (s : (transports A e g h).obj 0)
abbrev pathsInFibre := between ((initial A e g h).app s) (endpoint A e g h 0)

variable {s} (c : Contraction (finish s))
def carry : Map (lifts A e g h) (pathsInFibre s) :=
  (identify A e g h).to.thenMap (Pasting.Fillers.ResolutionPaths.pathMap (initial A e g h) c _)

include k

variable (A e g h) in
theorem transport_choices : Acyclic (transports A e g h) :=
  Pasting.Fillers.Moving.fixed_acyclic _ _ _ (evaluate_fib k.injective _)

variable (A g) in
theorem start_kan : KanObject (start A g) :=
  Pasting.Over.kan _ (evaluate_fib k.injective _) _

variable (s) in
theorem paths_kan : KanObject (pathsInFibre s) :=
  between_kan (start_kan A g k) _ _

theorem carry_equiv : HEquiv (carry c) :=
  (HEquiv.of_iso (identify A e g h)).comp
    (Pasting.Fillers.ResolutionPaths.equivalence _ c _ (transport_choices A e g h k)
      (Pasting.Fillers.Moving.start_kan _ _ _ (evaluate_fib k.injective _)) (start_kan A g k))

end Term.Colimit
end
end WeakUnits.Theta.Positive.PureSite
