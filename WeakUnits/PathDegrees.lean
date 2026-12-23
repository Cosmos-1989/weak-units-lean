module
public import WeakUnits.PureLevels

@[expose] public section

/-! # Path extension and the two-dimensional loop test with truncation supplied by completeness -/
namespace WeakUnits.Theta.Positive.PureSite
open Site Strings Collapse Rect
open Pasting (Arrow Simp Map TrivialFibration KanObject HEquiv)
noncomputable section
variable {n : Nat} {x y z : (theta n).Obj}


open Outer (CompleteSegal)
open Outer.UnitPaths.Globe (boundaries HasBound full_bound cutLast first two three four_bound
  first_bound two_bound three_bound segal)
open Pasting.Fillers (Level)

open Attachment
variable {P Q : SetPre (siteCat n)} {a b c : (siteCat n).Obj}

namespace Term
variable {p q r : Cell P}

open Bar Bar.Diagram.Base
open Pasting (Homotopic)
open Pasting.Fillers (Acyclic basepoint terminate)
open Pasting.Arc (atEnd)
namespace Step
variable (A : Step p) {Y : Pre (siteCat n)}
    (e : Fin 2 → (space (full A.larger) Y).obj 0) (g : (space A.smaller Y).obj 1)
    (h : ∀ j, (select Y (top A.smaller)).app (e j) = atEnd g j)

open Pasting.Fillers.Moving (side)

theorem on_cut {d : Nat} (k : Target d Y) :
    Outer.UnitPaths.Globe.relative d Y (Attachment.cut A.smaller A.topCell) := by
  rw [A.boundary,top_boundary]
  exact k.cells

theorem starting_fibre {d : Nat} (k : Target d Y) :
    Level d (side (evaluate Y (Attachment.cut A.smaller A.topCell)) (Interval.edge g A.topCell) 0) :=
  A.on_cut k _

theorem target_level {d : Nat} (k : Target (d+1) Y) : Level d (A.target e g h) := by
  rw [target_eq]
  exact Pasting.Fillers.Moving.lower _ _ _ (Interval.sides e g h _) (evaluate_fib k.fibrant.injective _)
    (A.starting_fibre g k)

variable {i : (Term.presentations p).Obj} (u : Obstruction.Connected (Term.presentations p).Hom i)
include u

include h in
theorem automatic (k : Target 1 Y) : Acyclic (A.paths e g) :=
  A.path_zero e g h k.fibrant u (A.target_level e g h k)

theorem criterion (k : Target 2 Y) (s : (A.choicesSpace e g h).obj 0)
    (v : (nerve (Term.presentations p)).obj 0) :
    Acyclic (A.paths e g) ↔ NullLoops (A.atNerve (Interval.problem e g h) s) v :=
  A.path_loops e g h k.fibrant u (A.target_level e g h k) s v

include h in
theorem contractible_if_exists (k : Target 2 Y)
    (r : Nonempty ((A.paths e g).obj 0)) : Acyclic (A.paths e g) :=
  A.one_type (Interval.problem e g h) k.fibrant u (A.target_level e g h k) r

end Step

end Term

end
end WeakUnits.Theta.Positive.PureSite
