module
public import WeakUnits.PrincipalStringEvaluation
public import WeakUnits.PrincipalHomotopyFibre

@[expose] public section

/-! # The map into the space of all maps out of the presentation nerve -/
namespace WeakUnits.Theta.Attachment
open Site Ordinary Bar
open Pasting (Simp Map Arrow PartialMap Sub KanObject KanFibration HEquiv SimpIso)
variable {C : Cat} {P : SetPre C} {B D : Part P} {T : Pre C}
  {x y z : C.Obj} {m n k : Nat} {K L : Simp} {U : Sub K}
namespace Stage.Intermediate
open Problem (read read_old read_given read_nat)
open Pasting (TrivialFibration)
variable {S : Stage B} {d : Problem B T U}
open Diagram.Base (constants readCone)


def observe (S : Stage B) (d : Problem B T U) :
    Map (choices S d) (Pasting.functions (nerve S.punctured) (S.target d)) :=
  (unpack S d).thenMap (S.based d).readCone

theorem observe_kan (S : Stage B) (d : Problem B T U) (k : InjectiveFibrant T) :
    KanFibration (observe S d) :=
  Diagram.NatMap.kan_seq (TrivialFibration.kan (iso S d).trivial)
    ((S.based d).readCone_kan (S.projection_kan d k))

theorem on_globe (a : (choices S d).obj n) (p : Bar.String S.punctured m)
    (v : Arrow m n) (t : K.obj m) :
    read (((observe S d).app a).app (p,v)) t (Arrow.ident _) =
      valueAt a t v (chart S (C.unit S.globe.src) p) :=
  ((evaluation a p v _ t).trans (T.ident _)).symm

abbrev obstruction (a : (choices S d).obj 0) :=
  S.obstruction d ((unpack S d).app a)

theorem obstruction_value (a : (choices S d).obj 0) (p : Bar.String S.punctured m)
    (t : K.obj m) :
    read ((obstruction a).app p) t (Arrow.ident _) =
      valueAt a t (Arrow.drop _) (chart S (C.unit S.globe.src) p) :=
  on_globe a p (Arrow.drop _) t

theorem constant_on_solution (a : d.solutions.obj n) :
    (observe S d).app ((fromSolution S d).app a) =
      (constants S.punctured (S.target d)).app ((d.localize S.globe.label).app a) := by
  change (S.based d).readCone.app (((fromSolution S d).thenMap (unpack S d)).app a) = _
  rw [solution_cone]
  exact ((S.based d).functionPullback.to.app ((S.compare d).app a)).meet

end Stage.Intermediate

end WeakUnits.Theta.Attachment
