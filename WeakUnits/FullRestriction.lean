module
public import WeakUnits.RightDiagram
public import WeakUnits.DistributeMorphisms
public import WeakUnits.SimplicialIso

@[expose] public section

/-! # Exchange of right extension with the omission of degeneracy maps -/
namespace WeakUnits.Theta
open Site

open Pasting (Arrow Simp Map simplex)
variable {C : Cat} {X Y Z T : Pre C} {K L M : Simp} {x y : C.Obj} {n m : Nat}

namespace Positive
open Strings Collapse.Wreath
variable {D : Cat} {W : Wide C} {V : Wide D} {F : Index V W}

namespace Index
variable {P Q R : Space W} {Y T : Space V} {z : C.Obj}



noncomputable section
open Ran
variable (F : Index V W) (A : Pre D) {B E : Pre D}

def forgetRight : Mor (restrict W (F.rightObj A)) (Strict.obj F (restrict V A)) :=
  Strict.lift (F := F) (P := restrict W (F.rightObj A)) (arrow V (F.eval A))

theorem forget_eval : ((F.forgetRight A).pull F).seq (Strict.counit F (restrict V A)) =
    arrow V (F.eval A) :=
  Strict.right (F := F) (P := restrict W (F.rightObj A)) _

variable {F A} {U : Forms V} {G : Forms W}
namespace ExactForms
variable (h : ExactForms F U G)
include h

def adjoint (a : Mor (P.pull F) (restrict V A)) : Mor P (restrict W (F.rightObj A)) :=
  G.back (fullLift (F := F) (h.push a))

theorem lift_eval (a : Mor (P.pull F) (restrict V A)) :
    ((h.adjoint a).pull F).seq (arrow V (F.eval A)) = a := by
  have e := congrArg (fun b : Transform ((G.lan P).pull F.toFun) A => ((G.eta P).pull F).seq (arrow V b))
    (full_lift (F := F) (h.push a))
  exact e.trans (h.push_back a)

theorem lift_one {g l : Mor P (restrict W (F.rightObj A))}
    (e : (g.pull F).seq (arrow V (F.eval A)) = (l.pull F).seq (arrow V (F.eval A))) :
    g = l := by
  have v : G.extend g = G.extend l := by
    apply full_unique (F := F)
    apply h.determines
    have u (a : Mor P (restrict W (F.rightObj A))) :=
      congrArg (fun b : Mor P (restrict W (F.rightObj A)) => (Mor.pull b F).seq (arrow V (F.eval A))) (G.back_extend a)
    exact (u g).trans (e.trans (u l).symm)
  exact (G.back_extend g).symm.trans ((congrArg G.back v).trans (G.back_extend l))

def restore (A : Pre D) :
    Mor (Strict.obj F (restrict V A)) (restrict W (F.rightObj A)) :=
  h.adjoint (Strict.counit F (restrict V A))

theorem right_left (A : Pre D) :
    (F.forgetRight A).seq (h.restore A) = (restrict W (F.rightObj A)).id := by
  apply h.lift_one
  exact (congrArg (fun b => ((F.forgetRight A).pull F).seq b)
    (h.lift_eval (Strict.counit F (restrict V A)))).trans (F.forget_eval A)

theorem left_right (A : Pre D) :
    (h.restore A).seq (F.forgetRight A) = (Strict.obj F (restrict V A)).id := by
  apply Strict.one
  exact (congrArg (fun b => ((h.restore A).pull F).seq b) (F.forget_eval A)).trans
    (h.lift_eval (Strict.counit F (restrict V A)))

def right_iso (A : Pre D) (x) :
    Pasting.SimpIso ((Strict.obj F (restrict V A)).obj x) ((restrict W (F.rightObj A)).obj x) where
  to := (h.restore A).val x
  inv := (F.forgetRight A).val x
  left z := congrArg (fun b => (Mor.val b x).app z) (h.left_right A)
  right z := congrArg (fun b : Mor (restrict W (F.rightObj A)) (restrict W (F.rightObj A)) =>
    (b.val x).app z) (h.right_left A)

end ExactForms
end


end Index
end Positive
end WeakUnits.Theta
