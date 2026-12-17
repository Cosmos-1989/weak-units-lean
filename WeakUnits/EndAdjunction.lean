module
public import WeakUnits.EvaluateEnd

@[expose] public section

/-! # The enriched inverse to the homotopy end comparison -/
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

variable (r : (derived (P.pull F) T).obj n)

def writeCone (x : C.Obj) (t : (P.obj x).obj k) (u : Arrow k n) :
    Bar.Cone (value F T x) (simplex k) where
  val p v := eval r (baseString p) (v.comp u) (feed P p t v)
  natural w p v := (eval_move r (baseString p) (v.comp u) w (feed P p t v)).trans
    (congrArg (fun y => (T.act (p.front w).leg (p.front w).mem).app
      (eval r (baseString (p.res w)) ((w.comp v).comp u) y)) (feed_move P p t v w))

def writeMap : Mor (P.tensor (simplex n)) (extend F T) where
  val x :=
    { app := fun t => writeCone r x t.1 t.2
      natural := fun u t => Bar.Cone.ext fun p v =>
        congrArg (fun z => eval r (baseString p) _ ((P.act p.last.arrow p.last.pos).app z))
          ((P.obj x).comp v u t.1) }
  natural := by
    intro x y k f h t
    refine Bar.Cone.ext fun p v => ?_
    exact congrArg (eval r (baseString p) (v.comp t.2))
      ((congrArg (P.act p.last.arrow p.last.pos).app ((P.act f h).natural v t.1).symm).trans
        (P.comp _ _ _ _ _))

def backward (F : Index V W) (P : Space W) (T : Space V) :
    Map (derived (P.pull F) T) (P.maps (extend F T)) := ⟨writeMap,fun _ _ => rfl⟩

theorem feed_principal (P : Space W) (p : Strand V m) (F : Index V W) (v : Arrow k m)
    (x : (P.obj (F.obj p.last)).obj k) :
    feed P ((principal p F).res v) x (Arrow.ident k) =
      ((P.pull F).act (p.rear v).val (p.rear v).property).app x := by
  have h : ((principal p F).res v).last.arrow = F.map (p.rear v).val := C.right _
  have eq {a b} {f g : C.hom a b} (s : W.has f) (t : W.has g) (z : (P.obj b).obj k)
      (e : f = g) : (P.act f s).app z = (P.act g t).app z := by cases e; rfl
  exact (congrArg (P.act _ ((principal p F).res v).last.pos).app ((P.obj _).ident x)).trans
    (eq _ _ _ h)

theorem read_write : family (writeMap r) = r := by
  apply Bar.Bifunctor.Family.ext
  intro m p u _
  apply Pasting.Map.ext
  intro k t
  exact (congrArg (fun z => (T.act (p.front t.2).val (p.front t.2).property).app
    (eval r (p.res t.2) (t.2.comp u) z)) (feed_principal P p F t.2 t.1)).trans
      (eval_at r p u t.2 t.1).symm

end Ran
end Positive
end WeakUnits.Theta
