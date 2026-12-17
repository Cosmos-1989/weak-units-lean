module
public import WeakUnits.MarkingPushout
public import WeakUnits.MarkingLifts
public import WeakUnits.TensorAdjunction

@[expose] public section

/-! # Restriction to the components where every marked vertex is equivalent to an identity -/
namespace WeakUnits.Theta
open Site

open Pasting (Arrow Simp Map simplex)
variable {C : Cat} {X Y Z T : Pre C} {K L M : Simp} {x y : C.Obj} {n m k : Nat}

open Pasting.Cylinder (const)
namespace Marks
variable {B : Collapses C} (A : Marks B X)

def evaluation (T : Pre C) (a : A.Idx) : Map (X.maps T) (T.obj (B.upper a.1)) where
  app p := (A.marked p a).app (Arrow.ident _)
  natural u p := (A.marked p a).natural u (Arrow.ident _)

def valid (T : Pre C) : Pasting.Sub (X.maps T) where
  has p := ∀ a : A.Idx, (T.act (B.arrow a.1)).saturation.has ((A.evaluation T a).app p)
  stable := by
    intro m n u p h a
    rw [(A.evaluation T a).natural]
    exact (T.act (B.arrow a.1)).saturation.stable u (h a)

theorem reflects (u : Arrow m n) {p : (X.maps T).obj n}
    (h : (A.valid T).has ((X.maps T).act u p)) : (A.valid T).has p := by
  intro a
  have e := h a
  rw [(A.evaluation T a).natural] at e
  exact (T.act (B.arrow a.1)).reflects u e

theorem components {p : (X.maps T).obj n} {q : (X.maps T).obj m}
    (e : (X.maps T).quotient.app p = (X.maps T).quotient.app q)
    (h : (A.valid T).has p) : (A.valid T).has q := by
  intro a
  obtain ⟨v,g⟩ := h a
  let f := A.evaluation T a
  exact ⟨v,g.trans ((f.quotient_natural _).trans
    ((congrArg f.components e).trans (f.quotient_natural _).symm))⟩

theorem restrict_valid (p : (A.attach.maps T).obj n) :
    (A.valid T).has ((A.inclusion.into T).app p) := by
  intro a
  let D := read p
  let P : Pasting.PartialMap (Pasting.Track.line (Pasting.full (simplex n)))
      (T.obj (B.upper a.1)) := ⟨fun t _ => (D.path a).app t,fun u t _ => (D.path a).natural u t⟩
  let Q : Pasting.PartialMap (Pasting.full (simplex n)) (T.obj (B.lower a.1)) :=
    ⟨fun t _ => (D.endMap a).app t,fun u t _ => (D.endMap a).natural u t⟩
  have e := Pasting.marked_start (T.act (B.arrow a.1)) P Q
    (Pasting.PartialMap.ext fun t _ => D.finish a t) (Arrow.ident n) trivial
  change (T.act (B.arrow a.1)).saturation.has ((D.path a).app (Arrow.ident n,const 0 n)) at e
  exact (D.start a (n := n) (Arrow.ident n)) ▸ e

def into (T : Pre C) : Map (A.attach.maps T) (A.valid T).toSimp where
  app p := ⟨_,A.restrict_valid p⟩
  natural _ _ := rfl

end Marks
end WeakUnits.Theta
