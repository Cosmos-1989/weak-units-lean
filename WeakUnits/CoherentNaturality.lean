module
public import WeakUnits.MarkedRectangles
public import WeakUnits.MarkedNaturality

@[expose] public section

/-! # Coherent restriction is natural in marked sources and in the target -/
namespace WeakUnits.Theta
open Site

open Pasting (Arrow Simp Map simplex)
variable {C : Cat} {X Y Z T : Pre C} {K L M : Simp} {x y : C.Obj} {n m k : Nat}

namespace Positive
open Strings Collapse.Wreath
variable {D : Cat} {W : Wide C} {V : Wide D} {F : Index V W}

variable {P Q R G H : Space W}
open Pasting (KanFibration TrivialFibration KanObject HEquiv Homotopic Homotopy)

namespace Ran

theorem coherent_input (F : Index V W) (a : Mor P Q) (R : Space W) :
    (a.into R).thenMap (coherent F P R) =
      (coherent F Q R).thenMap (contramap (a.pull F) (R.pull F)).induce := rfl

theorem coherent_target (F : Index V W) (P : Space W) (a : Mor Q R) :
    (a.out P).thenMap (coherent F P R) =
      (coherent F P Q).thenMap (into (P.pull F) (a.pull F)).induce := by
  apply Pasting.Map.ext
  intro n r
  apply by_eval
  intro m p u x
  refine (eval_strict F (r.seq a) p u x).trans ?_
  exact (a.natural _ (F.keep (p.hom 0 m (Nat.zero_le _) (Nat.le_refl _)).property) _).symm.trans
    (congrArg (a.val _).app (eval_strict F r p u x).symm)

end Ran

namespace Marking
variable {B : Collapses C} {A : Marking B P} {D : Marking B Q}

def after (A : Marking B P) (g : Transform T X) :
    Map (A.coherent T).toSimp (A.coherent X).toSimp :=
  Pasting.ComponentsOf.cut (Ran.into P (arrow W g)).induce
    (fun k i v w => carry g i (k i v w))

def Hom.before (h : Hom A D) (T : Pre C) :
    Map (D.coherent T).toSimp (A.coherent T).toSimp := by
  apply Pasting.ComponentsOf.cut (Ran.contramap h.map (restrict W T)).induce
  intro n p l i v w
  let j : Ran.Strand W n := Bar.String.const (J := Rect.params W) (B.upper i) n
  exact Eq.mp (congrArg (T.act (B.arrow i)).saturation.has (congrArg (Ran.eval p j (Arrow.ident n))
    ((h.map.val _).natural (Arrow.drop n) v).symm)) (l i _ (h.keep _ _ w))

end Marking

end Positive
end WeakUnits.Theta
