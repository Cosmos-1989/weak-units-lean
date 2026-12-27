module
public import Geometry.VertexLift

@[expose] public section

/-! # The local system of components of a Kan fibration -/

namespace WeakUnits.Geometry
open CategoryTheory Opposite
open scoped Simplicial

noncomputable section

open SSet Convexity
open scoped BigOperators

open scoped unitInterval
open Pasting
variable {m n : ℕ} {X Y : Pasting.Simp} {B : TopCat.{0}}

namespace Holonomy

open Pasting.Arc (atEnd Rel fibre)
variable {p : Pasting.Map X Y} {Z : Pasting.Simp} {f : Pasting.Map Z Y}

abbrev ClassAt (p : Pasting.Map X Y) (y : Y.obj 0) := (fibre p y).toSimp.components

def over {y : Y.obj 0} (x : X.obj 0) (e : p.app x = y) : ClassAt p y :=
  (fibre p y).toSimp.cls ⟨x,e.trans (Y.constant_zero y).symm⟩

theorem representative {y : Y.obj 0} (a : ClassAt p y) :
    ∃ (x : X.obj 0) (e : p.app x = y), over x e = a := by
  obtain ⟨x⟩ := a
  exact ⟨x.val,Eq.trans x.property (Y.constant_zero y),rfl⟩

theorem same_class {y : Y.obj 0} {x x' : X.obj 0} {e : p.app x = y} {e' : p.app x' = y} :
    over x e = over x' e' ↔ Rel p x x' :=
  ⟨fun h => Arc.from_fibre h,fun h => Arc.to_fibre h⟩

variable {u : Y.obj 1} {i j : Fin 2}

def atSide {v : X.obj 1} (e : p.app v = u) (i : Fin 2) : ClassAt p (atEnd u i) :=
  over (atEnd v i) ((Arc.natural p v i).trans (congrArg (fun a => atEnd a i) e))

def Across (p : Pasting.Map X Y) (u : Y.obj 1) (i j : Fin 2)
    (a : ClassAt p (atEnd u i)) (b : ClassAt p (atEnd u j)) :=
  ∃ (v : X.obj 1) (e : p.app v = u), atSide e i = a ∧ atSide e j = b

theorem lift_class (k : KanFibration p) (u : Y.obj 1) (i j : Fin 2)
    (a : ClassAt p (atEnd u i)) : ∃ b, Across p u i j a b := by
  obtain ⟨x,e,rfl⟩ := representative a
  obtain ⟨v,rfl,w⟩ := Arc.lift k u i x e
  exact ⟨_,v,w,rfl,rfl⟩

theorem Across.reverse {a : ClassAt p (atEnd u i)} {b : ClassAt p (atEnd u j)}
    (h : Across p u i j a b) : Across p u j i b a := by
  obtain ⟨v,e,r,s⟩ := h
  exact ⟨v,e,s,r⟩

theorem Across.unique (k : KanFibration p) {a : ClassAt p (atEnd u i)}
    {b c : ClassAt p (atEnd u j)} (h : Across p u i j a b) (l : Across p u i j a c) : b = c := by
  obtain ⟨v,e,r,rfl⟩ := h
  obtain ⟨w,g,s,rfl⟩ := l
  exact same_class.mpr (Arc.carry k (e.trans g.symm) i j (same_class.mp (r.trans s.symm)))

def transport (k : KanFibration p) (u : Y.obj 1) (i j : Fin 2) :
    ClassAt p (atEnd u i) ≃ ClassAt p (atEnd u j) where
  toFun a := (lift_class k u i j a).choose
  invFun b := (lift_class k u j i b).choose
  left_inv a := Across.unique k (lift_class k u j i _).choose_spec
    (lift_class k u i j a).choose_spec.reverse
  right_inv b := Across.unique k (lift_class k u i j _).choose_spec
    (lift_class k u j i b).choose_spec.reverse

theorem transport_eval (k : KanFibration p) (i j : Fin 2) {v : X.obj 1} (e : p.app v = u) :
    transport k u i j (atSide e i) = atSide e j :=
  Across.unique k (lift_class k u i j _).choose_spec ⟨v,e,rfl,rfl⟩

end Holonomy

end
end WeakUnits.Geometry
