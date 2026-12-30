module
public import WeakUnits.PairPathObstruction

@[expose] public section

/-! # Unrestricted endpoints on the ordinary colimit and paths along its proper part -/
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

abbrev paths := Indexed.Extensions (select Y (top A.boundaryPart)) e g

def Extends :=
  ∃ t, (∀ j, atEnd t j = e j) ∧ (select Y (top A.boundaryPart)).app t = g

theorem extends_iff : Extends A e g ↔ Nonempty ((paths A e g).obj 0) := by
  constructor
  · rintro ⟨_,a,b⟩
    exact Interval.from_edge a b
  rintro ⟨t⟩
  exact Indexed.edge t

abbrev lifts := A.localStage.target (Interval.problem e g h)
abbrev intermediate := Stage.Intermediate.choices A.localStage (Interval.problem e g h)
abbrev projection (A : Step p) (Y : Pre (siteCat n)) := evaluate Y (cut A.boundaryPart A.tip)
abbrev start := side (projection A Y) (Interval.edge g A.tip) 0

theorem lifts_eq :
    lifts A e g h = Indexed.Extensions (projection A Y) (Interval.ends e A.tip)
      (Interval.edge g A.tip) := Interval.local_path e g h _

theorem boundary_level {r : Nat} (z : Target r Y) : Level r (start A g) := by
  have d : Outer.UnitPaths.Globe.relative r Y (cut A.boundaryPart A.tip) := by
    rw [show cut A.boundaryPart A.tip = _ from A.local_boundary,top_boundary]
    exact z.cells
  exact d _

theorem lift_level {r : Nat} (z : Target (r+1) Y) : Level r (lifts A e g h) := by
  rw [lifts_eq]
  exact Pasting.Fillers.Moving.lower _ _ _ (Interval.sides e g h _)
    (evaluate_fib z.fibrant.injective _) (boundary_level A g z)

theorem intermediates (k : SegalFibrant (system n) Y) : Acyclic (intermediate A e g h) :=
  Stage.Intermediate.acyclic A.local_proper k _

end Term.Colimit
end
end WeakUnits.Theta.Positive.PureSite
