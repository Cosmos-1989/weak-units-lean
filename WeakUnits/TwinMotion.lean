module
public import WeakUnits.TwinSieve

@[expose] public section

/-! # A relative path from a cell to the degeneracy of its lower cell -/
namespace WeakUnits.Theta
open Site

open Pasting (Arrow Simp Map simplex)
variable {C : Cat} {X Y Z T : Pre C} {K L M : Simp} {x y : C.Obj} {n m k : Nat}

namespace Positive
open Strings Collapse.Wreath
variable {D : Cat} {W : Wide C} {V : Wide D} {F : Index V W}

namespace Twin
noncomputable section
open Pasting.Arc (atEnd Still)
open Boundary (under)
variable {S : Support C} {Z : Simp} {X : Pre (wreath C)}
  {A : Boundary (restrict W.step X) Z} {R : Shape C}

def Motion (T : Pre C) (s : Bool → C.hom x y) (r : C.hom y x)
    (a : (T.obj x).obj 0) (b : (T.obj y).obj 0) :=
  ∃ u : (T.obj y).obj 1, atEnd u 0 = b ∧ atEnd u 1 = (T.act r).app a ∧
    ∀ j, (T.act (s j)).app u = (T.obj x).constant a 1

theorem Motion.side {T : Pre C} {s : Bool → C.hom x y} {r : C.hom y x}
    {a : (T.obj x).obj 0} {b : (T.obj y).obj 0} (v : Motion T s r a b) (j) :
    (T.act (s j)).app b = a := by
  obtain ⟨u,rfl,_,e⟩ := v
  exact (Pasting.Arc.natural _ _ _).trans ((congrArg (fun t => atEnd t 0) (e j)).trans
    (Pasting.Arc.constant _ _))

theorem Motion.congr {T : Pre C} {s : Bool → C.hom x y} {r : C.hom y x}
    {a c : (T.obj x).obj 0} {b d : (T.obj y).obj 0} (v : Motion T s r a b)
    (h : a = c) (k : b = d) : Motion T s r c d := by cases h; cases k; exact v

theorem Motion.start {n} {T : Pre (theta (n+1))} {Z : Simp}
    {E : Boundary (restrict (site n).step T) Z}
    {a : (Outer.ob T).obj 0} {b : (Outer.arr T).obj 0}
    (k : Pasting.KanFibration (Outer.edgeBase E)) :
    Motion T (Disks.start n).faces.face (Disks.start n).down a b ↔
      Outer.Same E b ((Outer.one T).app a) := by
  constructor
  · rintro ⟨u,l,r,h⟩
    refine Pasting.Arc.Rel.step (u := u) ?_ l r
    exact ⟨(Outer.edgeBase E).app ((Outer.one T).app a),
      Boundary.Pair.ext ((h false).trans
        (congrArg (fun t => (Outer.ob T).constant t 1) (Outer.dom_one a).symm))
        ((h true).trans (congrArg (fun t => (Outer.ob T).constant t 1) (Outer.cod_one a).symm))⟩
  intro h
  obtain ⟨u,l,r,g⟩ := h.compress k
  refine ⟨u,l,r,?_⟩
  have e := Outer.still_ends g 1
  erw [r,Outer.dom_one,Outer.cod_one] at e
  intro j
  cases j
  · exact e.1
  exact e.2
end
end Twin
end Positive
end WeakUnits.Theta
