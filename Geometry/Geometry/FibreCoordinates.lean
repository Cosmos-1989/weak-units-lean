module
public import Geometry.FibreClasses

@[expose] public section

/-! # Coordinatizing the local system on a selected base component -/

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

variable (k : KanFibration p) {y : Y.obj 0}

include k in
theorem connected_equiv {z : Y.obj 0} (h : Y.cls y = Y.cls z) :
    Nonempty (ClassAt p y ≃ ClassAt p z) := by
  have l : Components.Path Y.edges y z := Quotient.exact h
  clear h
  induction l with
  | step e =>
    obtain ⟨u,rfl,rfl⟩ := e
    exact ⟨transport k u 0 1⟩
  | rev _ h => exact ⟨h.some.symm⟩
  | concat _ _ h t => exact ⟨h.some.trans t.some⟩

variable (c : Y.components) (T : Type)

/-- One copy of the component set of a fibre for every vertex in c. -/
structure Frames (p : Pasting.Map X Y) (c : Y.components) (T : Type) where
  coord : ∀ y, Y.cls y = c → ClassAt p y ≃ T
  base : T

def frames (x : X.obj 0) : Frames p (Y.cls (p.app x)) (ClassAt p (p.app x)) :=
  ⟨fun _ h => (connected_equiv k h).some,over x rfl⟩

namespace Frames

variable {c T} (d : Frames p c T)

open Classical in
def tag (x : X.obj 0) : T :=
  if h : Y.cls (p.app x) = c then d.coord _ h (over x rfl) else d.base

theorem tag_eq {x : X.obj 0} (e : p.app x = y) (w : Y.cls y = c) :
    d.tag x = d.coord y w (over x e) := by
  subst y
  exact dite_eq_left w

theorem faithful {x x' : X.obj 0} (w : Y.cls (p.app x) = c) (l : p.app x' = p.app x)
    (e : d.tag x = d.tag x') : Rel p x x' := by
  rw [d.tag_eq rfl w,d.tag_eq l w] at e
  exact same_class.mp ((d.coord _ w).injective e)

theorem exists_tag (w : Y.cls y = c) (t : T) :
    ∃ x, p.app x = y ∧ d.tag x = t := by
  obtain ⟨x,e,g⟩ := representative ((d.coord _ w).symm t)
  exact ⟨x,e,(d.tag_eq e w).trans
    ((congrArg (d.coord _ w) g).trans ((d.coord _ w).apply_symm_apply _))⟩

open Classical in
def action (u : Y.obj 1) : Equiv.Perm T :=
  if h : Y.cls (atEnd u 0) = c then
    (d.coord _ ((Arc.same u).symm.trans h)).symm.trans
      ((transport k u 1 0).trans (d.coord _ h))
  else 1

theorem external {u : Y.obj 1} (e : Y.cls (atEnd u 0) ≠ c) : d.action k u = 1 := dite_eq_right e

theorem along (v : X.obj 1) :
    d.tag (atEnd v 0) = d.action k (p.app v) (d.tag (atEnd v 1)) := by
  let u := p.app v
  have h₀ : p.app (atEnd v 0) = atEnd u 0 := Arc.natural p v 0
  have h₁ : p.app (atEnd v 1) = atEnd u 1 := Arc.natural p v 1
  by_cases h : Y.cls (atEnd u 0) = c
  · have j := (Arc.same u).symm.trans h
    rw [d.tag_eq h₀ h,d.tag_eq h₁ j]
    unfold action
    rw [dite_eq_left h]
    change _ = d.coord _ h (transport k u 1 0
      ((d.coord _ j).symm (d.coord _ j (over (atEnd v 1) h₁))))
    rw [Equiv.symm_apply_apply]
    exact congrArg (d.coord _ h) (transport_eval k 1 0 (v := v) (u := u) rfl).symm
  have nh₀ : Y.cls (p.app (atEnd v 0)) ≠ c := by rw [h₀]; exact h
  have nh₁ : Y.cls (p.app (atEnd v 1)) ≠ c := by rw [h₁,← Arc.same]; exact h
  rw [d.external k h,tag,tag,dite_eq_right nh₀,dite_eq_right nh₁]
  rfl

end Frames

end Holonomy

end
end WeakUnits.Geometry
