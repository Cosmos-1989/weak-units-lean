module
public import WeakUnits.PureNullSubstitution
public import WeakUnits.StagePaths

@[expose] public section

/-! # Path extension for one pure composite with the endpoints and all proper factors fixed -/
namespace WeakUnits.Theta.Positive.PureSite
open Site Strings Collapse Rect
open Pasting (Arrow Simp Map TrivialFibration KanObject HEquiv)
noncomputable section
variable {n : Nat} {x y z : (theta n).Obj}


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
    (k : SegalFibrant (system n) Y)

abbrev paths := Indexed.Extensions (select Y (top A.smaller)) e g
abbrev target := A.stage.target (Interval.problem e g h)
abbrev choicesSpace := (A.stage.family (Interval.problem e g h)).limit

theorem target_eq : A.target e g h =
    Indexed.Extensions (evaluate Y (Attachment.cut A.smaller A.topCell))
      (Interval.ends e A.topCell) (Interval.edge g A.topCell) :=
  Interval.local_path e g h _

include k

theorem path_criterion :
    Acyclic (A.choicesSpace e g h) ∧
    ∀ s : (A.choicesSpace e g h).obj 0,
      ((∃ t, (∀ j, atEnd t j = e j) ∧ (select Y (top A.smaller)).app t = g) ↔
        ∃ z, Homotopic (A.atNerve (Interval.problem e g h) s)
          ((terminate _).thenMap (basepoint z))) :=
  ⟨A.choices _ k,fun s => (Interval.edge_iff e g h).trans (A.extends_iff _ k s)⟩

include h in
theorem path_contraction (c : Contracts (Term.presentations p)) : Acyclic (A.paths e g) :=
  A.contractible (Interval.problem e g h) k c

variable {i : (Term.presentations p).Obj} (u : Obstruction.Connected (Term.presentations p).Hom i)

include u

theorem path_zero (z : Pasting.Truncated (A.target e g h)) : Acyclic (A.paths e g) :=
  A.zero_type _ k u z

theorem path_one (z : OneType (A.target e g h))
    (w : ∃ t, (∀ j, atEnd t j = e j) ∧ (select Y (top A.smaller)).app t = g) :
    Acyclic (A.paths e g) :=
  A.one_type _ k u z ((Interval.edge_iff e g h).mp w)

theorem path_loops (z : OneType (A.target e g h)) (s : (A.choicesSpace e g h).obj 0)
    (v : (nerve (Term.presentations p)).obj 0) :
    Acyclic (A.paths e g) ↔ NullLoops (A.atNerve (Interval.problem e g h) s) v :=
  A.loops _ k u z s v

end Step

end Term

end
end WeakUnits.Theta.Positive.PureSite
