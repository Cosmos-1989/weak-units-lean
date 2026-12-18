module
public import WeakUnits.SmallEvaluation

@[expose] public section

/-! # A label on a point or one arrow is determined by its rectangular value -/
namespace WeakUnits.Theta
open Site

open Pasting (Arrow Simp Map simplex)
variable {C : Cat} {X Y Z T : Pre C} {K L M : Simp} {x y : C.Obj} {n m k : Nat}

namespace Positive
open Strings Collapse.Wreath
variable {D : Cat} {W : Wide C} {V : Wide D} {F : Index V W}

open Pasting (KanFibration TrivialFibration KanObject HEquiv Homotopic Homotopy)

namespace Rect
noncomputable section
namespace Prolong
open Unital (outer)
open Pasting (SimpIso)
open Ran (identical)
variable {s t r : C.Obj} {a b d : Nat}

variable {R : Space (lattice C)} {Z : Simp} (O : Objects R Z)
open Ran.Strict (probe address)
open Unital.Ordinal (Vtx atVertex)

variable {S : Shape C}
def atShape (q : ((extended R).obj S).obj n) (p : Hom (block a s) S)
    (h : Increasing p.outer) (u : Arrow m n) :=
  (q.val (a,s)).app (m := m) (⟨(),p,h,fun _ _ _ => trivial⟩,u)

theorem via_square (q : ((extended R).obj S).obj n) (p : Hom (block b t) S)
    (h : Increasing p.outer) (v : Arrow a b) (g : Increasing v)
    (f : C.hom s t) (u : Arrow m n) :
    atShape q (mul (uniform v f) p) (g.comp h) u =
      (act R v g f).app (atShape q p h u) :=
  q.natural (x := (a,s)) (y := (b,t)) (n := m) (v,f) ⟨g,trivial⟩
    (⟨(),p,h,fun _ _ _ => trivial⟩,u)

theorem at_unit (q : ((extended R).obj (block b t)).obj n) (p : Arrow a b)
    (h : Increasing p) (f : C.hom s t) (u : Arrow m n) :
    atShape q (uniform p f) h u =
      (act R p h f).app ((R.obj (b,t)).act u (((ε R).val (b,t)).app q)) := by
  have v := via_square q (Theta.unit _) (Increasing.ident _) p h f u
  have e := (q.val (b,t)).natural u (Ran.Strict.gen (Unital.outer C) (block b t),Arrow.ident n)
  have y : atShape q (uniform p f) h u =
      atShape q (mul (uniform p f) (Theta.unit _)) (h.comp (Increasing.ident _)) u :=
    congrArg (fun x : address (index C) (block b t) (a,s) =>
      (q.val _).app (m := m) (x,u)) (Sigma.ext rfl (heq_of_eq (Subtype.ext (Theta.right _).symm)))
  exact y.trans (v.trans (congrArg (act R p h f).app e))

theorem point {p q : Hom (block 0 s) S} (h : p.outer.first = q.outer.first) : p = q := by
  refine Hom.ext (Arrow.ext fun i hi => ?_) (fun i => Fin.elim0 i)
  obtain rfl := Nat.eq_zero_of_le_zero hi
  exact h

include O in
theorem vertex_at (q : ((extended R).obj S).obj n) (p : Hom (block 0 s) S)
    (h : Increasing p.outer) (u : Arrow m n) :
    atShape q p h u = (rotate O s C.pt).app
      (atShape q (s := C.pt) (Strings.vertex S p.outer.first (p.outer.bound _ _))
        (Unital.Extension.fromPoint _) u) := by
  let v := Strings.vertex S p.outer.first (p.outer.bound _ _)
  have a := via_square (a := 0) (b := 0) (t := C.pt) q v
    (Unital.Extension.fromPoint _) (Arrow.ident _) (Increasing.ident _) (C.last s) u
  refine Eq.trans ?_ (a.trans (on_zero O _ _ _ _))
  exact congrArg (fun z : address (index C) S (0,s) => (q.val _).app (m := m) (z,u))
    (Sigma.ext rfl (heq_of_eq (Subtype.ext (point (p := p) (q := mul (uniform (Arrow.ident 0) (C.last s)) v) rfl))))

end Prolong
end
end Rect

end Positive
end WeakUnits.Theta
