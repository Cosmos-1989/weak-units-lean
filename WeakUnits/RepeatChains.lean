module
public import WeakUnits.UnitalizationTest
public import WeakUnits.BlockFamilies

@[expose] public section

/-! # The semi-simplicial diagram of strings whose edges are all marked -/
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

open Pasting.ComponentsOf (Closed Preserves cut)
namespace Extension
variable {a b : Entry W x}

open Repetition (disk Term CatAt shape top leg)
open Ordinal (Vtx atVertex)
variable {P : Space (outer C)} (A : Marks (disk C) P) {S D R : Shape C}

open Row (ord)
open Bar (Diagram)
open Pasting.ComponentsOf (Closed)

theorem bright {f : Hom S D} (h : Increasing f.outer) : (outer C).has f :=
  ⟨h,fun _ _ _ => trivial⟩

def act (P : Space (outer C)) (f : Hom S D) (h : Increasing f.outer) :
    Map (P.obj D) (P.obj S) := P.act f (bright h)

theorem by_arrow {f g : Hom S D} {h : Increasing f.outer} {l : Increasing g.outer}
    (e : f = g) (t : (P.obj D).obj n) : (act P f h).app t = (act P g l).app t := by
  subst g
  rfl

theorem by_comp {f : Hom S D} {g : Hom D R} {u : Hom S R}
    {h : Increasing f.outer} {l : Increasing g.outer} {w : Increasing u.outer}
    (e : mul f g = u) (t : (P.obj R).obj n) :
    (act P f h).app ((act P g l).app t) = (act P u w).app t :=
  (P.comp f g (bright h) (bright l) t).trans (by_arrow (h := h.comp l) e t)

def allMarked (m : Nat) : Sub (P.obj (horizontal C m)) where
  has t := ∀ (f : Arrow 1 m) (h : Increasing f),
    (A.sub ()).has ((act P (Theta.lift (susp C.pt) f) h).app t)
  stable := by
    intro k n u x d f h
    rw [(act P _ h).natural]
    exact (A.sub ()).stable u (d f h)

theorem all_closed (m : Nat) : Closed (allMarked A m) := by
  intro n l t v e p f h
  let s := act P (Theta.lift (susp C.pt) f) h
  exact A.closed () ((s.quotient_natural t).trans ((congrArg s.components e).trans
    (s.quotient_natural v).symm)) (p f h)

def chainMap (f : ord.Hom m n) :
    Map (allMarked A n).toSimp (allMarked A m).toSimp :=
  Pasting.ComponentsOf.cut (act P (Theta.lift (horizontal C m) f.val) f.property) (by
    intro k v h g l
    exact (congrArg (A.sub ()).has (by_comp (P := P) (f := Theta.lift (susp C.pt) g) (g := Theta.lift (horizontal C m) f.val)
      (h := l) (l := f.property) (u := Theta.lift (susp C.pt) (g.comp f.val))
      (w := l.comp f.property) (horizontal_ext rfl) v)).mpr (h _ _))

def repeats : Diagram ord where
  obj n := (allMarked A n).toSimp
  res f := chainMap A f
  unit := by
    intro j k t
    exact Subtype.ext ((by_arrow (P := P) (f := Theta.lift (horizontal C j) (Arrow.ident j))
      (h := Increasing.ident j) (g := Theta.unit (horizontal C j)) (l := Increasing.ident j)
      (horizontal_ext rfl) t.val).trans (P.ident _))
  comp := by
    intro i j k m f g t
    exact Subtype.ext (by_comp (P := P) (f := Theta.lift (horizontal C i) f.val)
      (g := Theta.lift (horizontal C j) g.val) (h := f.property) (l := g.property)
      (u := Theta.lift (horizontal C i) (f.val.comp g.val)) (w := f.property.comp g.property)
      (horizontal_ext rfl) t.val)

end Extension

end
end Unital

end Positive
end WeakUnits.Theta
