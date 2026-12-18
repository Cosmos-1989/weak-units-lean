module
public import WeakUnits.MarkedRightExtension

@[expose] public section

/-! # Detecting the images of strict degeneracies on all simplicial parameters -/
namespace WeakUnits.Theta
open Site

open Pasting (Arrow Simp Map simplex)
variable {C : Cat} {X Y Z T : Pre C} {K L M : Simp} {x y : C.Obj} {n m k : Nat}

namespace Positive
open Strings Collapse.Wreath
variable {D : Cat} {W : Wide C} {V : Wide D} {F : Index V W}

variable {P Q R G H : Space W}
open Pasting (KanFibration TrivialFibration KanObject HEquiv Homotopic Homotopy)

namespace Unital
noncomputable section
open Entire (whole)
open Pasting (Sub)
variable {B : Collapses C}

open Ran
abbrev mapsFrom (W : Wide C) (X T : Pre C) := derived (restrict W X) (restrict W T)

def marks (W : Wide C) (B : Collapses C) (X : Pre C) :
    Marking B (restrict W X) where
  has i v := ∃ t, (X.act (B.arrow i)).app t = v

def diagonal (r : (mapsFrom W X T).obj n) (x : C.Obj) :
    Map (times (X.obj x) (simplex n)) (T.obj x) where
  app t := eval r (Bar.String.const (J := Rect.params W) x _) t.2 t.1
  natural := by
    intro k m u t
    refine Eq.trans ?_ (eval_move r (Bar.String.const (J := Rect.params W) x m) t.2 u t.1).symm
    refine Eq.trans ?_ (T.ident _).symm
    exact congrArg (eval r (Bar.String.const (J := Rect.params W) x k) (u.comp t.2))
      (X.ident _).symm

theorem image_ok {r : (mapsFrom W X T).obj n}
    (h : ((marks W B X).coherent T).has r) (i : B.kind)
    (v : (X.obj (B.lower i)).obj m) (u : Arrow m n) :
    (T.act (B.arrow i)).saturation.has
      ((diagonal r (B.upper i)).app (m := m) ((X.act (B.arrow i)).app v,u)) := by
  let d := diagonal r (B.upper i)
  let a : Arrow 0 m := Arrow.pick 0
  let x := (X.obj _).act a v
  let z := (X.act (B.arrow i)).app x
  have g := h i z ⟨x,rfl⟩
  apply (T.act (B.arrow i)).reflects a
  refine (congrArg (T.act (B.arrow i)).saturation.has
    ((d.natural a ((X.act (B.arrow i)).app v,u)).symm.trans ?_)).mpr ((T.act (B.arrow i)).saturation.stable (a.comp u) g)
  refine Eq.trans ?_ (d.natural (a.comp u) ((X.obj _).constant z n,Arrow.ident n))
  apply congrArg (d.app (m := 0))
  refine Prod.ext ?_ rfl
  exact ((X.act (B.arrow i)).natural a v).symm.trans
    (((X.obj _).constant_natural z (a.comp u)).trans ((X.obj _).constant_zero z)).symm

theorem image_iff (B : Collapses C) (r : (mapsFrom W X T).obj n) :
    ((marks W B X).coherent T).has r ↔
      ∀ i {m} (v : (X.obj (B.lower i)).obj m) (u : Arrow m n),
        (T.act (B.arrow i)).saturation.has
          ((diagonal r (B.upper i)).app (m := m) ((X.act (B.arrow i)).app v,u)) := by
  refine ⟨fun h i _ => image_ok h i,?_⟩
  rintro h i _ ⟨v,rfl⟩
  exact (congrArg (T.act (B.arrow i)).saturation.has
    (congrArg (fun y => (diagonal r (B.upper i)).app (m := n) (y,Arrow.ident n))
    ((X.act (B.arrow i)).natural (Arrow.drop n) v))).mp
    (h i ((X.obj _).constant v n) (Arrow.ident n))

end
end Unital

end Positive
end WeakUnits.Theta
