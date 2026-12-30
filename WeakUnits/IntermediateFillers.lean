module
public import WeakUnits.PrincipalPushoutSquare
public import WeakUnits.SegalStringAttachment
public import WeakUnits.ResolvedFillers

@[expose] public section

/-! # The relative extension problem on the intermediate presheaf -/
namespace WeakUnits.Theta.Attachment
open Site Ordinary Bar
open Pasting (Simp Map Arrow PartialMap Sub KanObject KanFibration HEquiv SimpIso)
variable {C : Cat} {P : SetPre C} {B D : Part P} {T : Pre C}
  {x y z : C.Obj} {m n k : Nat} {K L : Simp} {U : Sub K}
namespace Stage.Intermediate
open Problem (read read_old read_given read_nat)
open Pasting (TrivialFibration)
variable {S : Stage B} {d : Problem B T U}

def augment (S : Stage B) : Transform S.intermediate P.const :=
  (Replacements.simplify S.old).thenMap (project S.domain)

def start (S : Stage B) (T : Pre C) :
    Map (space (full P) T) (S.intermediate.maps T) :=
  (fullLabels P T).inv.thenMap ((augment S).into T)

def restrict (S : Stage B) (T : Pre C) : Map (S.intermediate.maps T) (space B T) :=
  (S.inclusion.into T).thenMap (labels B T).to

theorem restrict_start (S : Stage B) (q : (space (full P) T).obj n) :
    (restrict S T).app ((start S T).app q) = (select T (top B)).app q :=
  Label.ext fun _ _ => (T.obj _).ident _

abbrev choices (S : Stage B) (d : Problem B T U) :=
  Pasting.Fillers.space (restrict S T) (d.given.post (start S T)) d.base

theorem square (S : Stage B) (d : Problem B T U) :
    (d.given.post (start S T)).post (restrict S T) =
      d.base.restr (Pasting.Fillers.inc U) :=
  PartialMap.ext fun t h => (restrict_start S (d.given.val t h)).trans
    (Pasting.val_eq d.agree t h)

theorem acyclic {R : Support C} (h : S.Proper R) (k : SegalFibrant R T)
    (d : Problem B T U) : Pasting.Fillers.Acyclic (choices S d) :=
  Pasting.Fillers.of_trivial_fibration (square S d)
    (TrivialFibration.seq (Replacements.on_relative h k) (labels B T).trivial)

def fromSolution (S : Stage B) (d : Problem B T U) :
    Map d.solutions (choices S d) :=
  Pasting.Fillers.OverInclusion.extend d.given d.base (restrict_start S)

end Stage.Intermediate

end WeakUnits.Theta.Attachment
