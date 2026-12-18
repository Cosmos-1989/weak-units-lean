module
public import WeakUnits.StrictRight

@[expose] public section

/-! # The adjunction on diagrams and preservation of injective fibrancy -/
namespace WeakUnits.Theta
open Site

open Pasting (Arrow Simp Map simplex)
variable {C : Cat} {X Y Z T : Pre C} {K L M : Simp} {x y : C.Obj} {n m k : Nat}

namespace Positive
open Strings Collapse.Wreath
variable {D : Cat} {W : Wide C} {V : Wide D} {F : Index V W}

namespace Ran
variable {P Q R : Space W} {Y T : Space V} {z : C.Obj}

open Pasting (functions)
open Pasting.Functions (change)
variable {L : Space V} {s t u : D.Obj} {l : Nat}

namespace Strict
open Probes (idAt single)
open Pasting (SimpIso HEquiv KanObject KanFibration TrivialFibration)
variable (F : Index V W) (Y : Space V)

variable {F Y}

def lift (a : Mor (P.pull F) Y) : Mor P (obj F Y) where
  val x :=
    { app t :=
        { val s :=
            { app z := (a.val s).app ((P.act z.1.2.val z.1.2.property).app ((P.obj x).act z.2 t))
              natural u z := (congrArg (a.val s).app
                ((congrArg (P.act z.1.2.val z.1.2.property).app ((P.obj x).comp u z.2 t).symm).trans
                  ((P.act _ _).natural u _))).trans ((a.val s).natural u _) }
          natural f h z := (congrArg (a.val _).app
            (P.comp (F.map f) z.1.2.val (F.keep h) z.1.2.property _).symm).trans (a.natural f h _) }
      natural u t := Mor.ext fun _ _ z => congrArg (a.val _).app
        (congrArg (P.act _ z.1.2.property).app ((P.obj x).comp z.2 u t)) }
  natural f h t := Mor.ext fun _ _ z => congrArg (a.val _).app
    ((congrArg (P.act _ z.1.2.property).app ((P.act f h).natural z.2 t).symm).trans
      (P.comp _ _ _ _ _))

def restrictTo (g : Mor P (obj F Y)) := (g.pull F).seq (counit F Y)

theorem right (a : Mor (P.pull F) Y) : restrictTo (lift a) = a :=
  Mor.ext fun _ _ t => congrArg (a.val _).app ((P.ident _).trans ((P.obj _).ident t))

theorem left (g : Mor P (obj F Y)) : lift (restrictTo g) = g := by
  apply Mor.ext
  intro x n t
  apply Mor.ext
  rintro d m ⟨⟨⟨⟩,f,h⟩,u⟩
  have e := (g.natural f h ((P.obj x).act u t)).trans
    (congrArg ((obj F Y).act f h).app ((g.val x).natural u t))
  refine (congrArg (counit F Y |>.val d).app e).trans ?_
  exact congrArg (fun z : address F x d => (((g.val x).app t).val d).app (m := m) (z,u))
    (Sigma.ext rfl (heq_of_eq (Subtype.ext (C.left _))))

theorem one {g l : Mor P (obj F Y)} (h : restrictTo g = restrictTo l) : g = l :=
  (left g).symm.trans ((congrArg lift h).trans (left l))

theorem fibrant (F : Index V W) (k : Fibrant Y) : Fibrant (obj F Y) := by
  intro P Q f i v g
  obtain ⟨a,h⟩ := k (f.pull F) (fun s => i (F.obj s)) (fun s => v (F.obj s)) (restrictTo g)
  exact ⟨lift a,one (show (f.pull F).seq (restrictTo (lift a)) = _ by rw [right,h])⟩

end Strict

end Ran
end Positive
end WeakUnits.Theta
