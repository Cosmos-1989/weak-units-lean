module
public import WeakUnits.CoherentRestriction
public import WeakUnits.ComponentRestriction
public import WeakUnits.DetectMarking

@[expose] public section

/-! # Objectwise evaluation of coherent transformations and their marked components -/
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

def evaluate (P Q : Space W) (x : C.Obj) (t : (P.obj x).obj 0) :
    Map (derived P Q) (Q.obj x) where
  app {n} r := eval r (Bar.String.const (J := Rect.params W) x n) (Arrow.ident n) ((P.obj x).constant t n)
  natural := by
    intro m n u r
    refine Eq.trans ?_ (eval_move r (Bar.String.const (J := Rect.params W) x n) (Arrow.ident n) u
      ((P.obj x).constant t n)).symm
    refine Eq.trans ?_ (Q.ident _).symm
    exact congrArg (eval r (Bar.String.const (J := Rect.params W) x m) u)
      (((P.obj x).constant_natural t u).symm.trans (P.ident _).symm)

theorem evaluate_strict (x : C.Obj) (t : (P.obj x).obj 0) (f : (P.maps Q).obj n) :
    (evaluate _ _ x t).app ((asDerived P Q).app f) =
      (f.val x).app (m := n) ((P.obj x).constant t n,Arrow.ident n) :=
  (eval_strict (identical W) f (Bar.String.const (J := Rect.params W) x n) (Arrow.ident n)
    ((P.obj x).constant t n)).trans (Q.ident _)

end Ran

namespace Marking
variable {B : Collapses C} (A : Marking B P)

def coherent (T : Pre C) : Pasting.Sub (Ran.derived P (restrict W T)) where
  has r := ∀ i v, A.has i v → (T.act (B.arrow i)).saturation.has
    ((Ran.evaluate P (restrict W T) (B.upper i) v).app r)
  stable := by
    intro m n u p h i v g
    rw [(Ran.evaluate _ _ _ _).natural]
    exact (T.act (B.arrow i)).saturation.stable u (h _ _ g)

theorem coherent_closed (T : Pre C) : Pasting.ComponentsOf.Closed (A.coherent T) := by
  intro n m p q e h i v w
  obtain ⟨a,g⟩ := h i v w
  let f := Ran.evaluate P (restrict W T) (B.upper i) v
  exact ⟨a,g.trans ((f.quotient_natural _).trans
    ((congrArg f.components e).trans (f.quotient_natural _).symm))⟩

theorem strict_iff (T : Pre C) (f : (P.maps (restrict W T)).obj n) :
    (A.coherent T).has ((Ran.asDerived P _).app f) ↔ (A.valid T).has f := by
  apply forall_congr'
  intro i
  apply forall_congr'
  intro v
  exact imp_congr_right fun _ => iff_of_eq (congrArg (T.act (B.arrow i)).saturation.has
    (Ran.evaluate_strict (B.upper i) v f))

end Marking


end Positive
end WeakUnits.Theta
