module
public import WeakUnits.MarkedMapping
public import WeakUnits.EnrichedKan

@[expose] public section

/-! # Marked components for positive diagrams and the marking transported along the unit -/
namespace WeakUnits.Theta
open Site

open Pasting (Arrow Simp Map simplex)
variable {C : Cat} {X Y Z T : Pre C} {K L M : Simp} {x y : C.Obj} {n m k : Nat}

namespace Positive
variable {W : Wide C} {P Q R : Space W} {B : Collapses C}

structure Marking (B : Collapses C) (P : Space W) where
  has : ∀ i, (P.obj (B.upper i)).obj 0 → Prop

namespace Marking
variable (A : Marking B P)

def eval (T : Pre C) (i : B.kind) (v : (P.obj (B.upper i)).obj 0) :
    Map (P.maps (restrict W T)) (T.obj (B.upper i)) where
  app p := (p.val _).app ((P.obj _).constant v _,Arrow.ident _)
  natural := by
    intro m n u p
    exact (congrArg (fun z => (p.val (B.upper i)).app (m := m) (z,u))
      ((P.obj _).constant_natural v u).symm).trans
        ((p.val _).natural u ((P.obj _).constant v n,Arrow.ident n))

def valid (T : Pre C) : Pasting.Sub (P.maps (restrict W T)) where
  has p := ∀ i v, A.has i v → (T.act (B.arrow i)).saturation.has ((eval T i v).app p)
  stable := by
    intro m n u p h i v g
    rw [(eval T i v).natural]
    exact (T.act (B.arrow i)).saturation.stable u (h _ _ g)

theorem components {p : (P.maps (restrict W T)).obj n} {q : (P.maps (restrict W T)).obj m}
    (e : (P.maps (restrict W T)).quotient.app p = (P.maps (restrict W T)).quotient.app q)
    (h : (A.valid T).has p) : (A.valid T).has q := by
  intro i v w
  obtain ⟨a,g⟩ := h i v w
  let f := eval (B := B) (P := P) T i v
  exact ⟨a,g.trans ((f.quotient_natural _).trans
    ((congrArg f.components e).trans (f.quotient_natural _).symm))⟩

variable (F : Forms W)
def image : Marks B (F.lan P) where
  has i v := ∃ t, A.has i t ∧ ((F.eta P).val _).app t = v

theorem carried (i : B.kind) (v : (P.obj (B.upper i)).obj 0) (h : A.has i v) :
    (A.image F).has i (((F.eta P).val _).app v) :=
  ⟨v,h,rfl⟩

theorem eval_image (p : ((F.lan P).maps T).obj n) (i : B.kind)
    (v : (P.obj (B.upper i)).obj 0) (h : A.has i v) :
    ((A.image F).evaluation T ⟨i,_,A.carried F i v h⟩).app p =
      (eval (B := B) (P := P) T i v).app ((F.enriched P T).to.app p) :=
  congrArg (fun z => (p.val (B.upper i)).app (m := n) (z,Arrow.ident n))
    (((F.eta P).val _).natural (Arrow.drop n) v).symm

theorem image_iff (p : ((F.lan P).maps T).obj n) :
    ((A.image F).valid T).has p ↔ (A.valid T).has ((F.enriched P T).to.app p) := by
  constructor
  · intro h i v w
    rw [← A.eval_image F p i v w]
    exact h ⟨i,_,A.carried F i v w⟩
  rintro h ⟨i,_,v,w,rfl⟩
  exact (A.eval_image F p i v w).symm ▸ h i v w

end Marking
end Positive
end WeakUnits.Theta
