module
public import WeakUnits.PartialTrackLift
public import WeakUnits.HomotopyClasses

@[expose] public section

/-! # Paths on vertices with fixed image in a base simplicial set -/
namespace WeakUnits.Pasting
open Theta (times)
open Cylinder (const)
variable {K L X Y Z : Simp} {U V W : Sub K} {n m k : Nat}

variable {A B C D : Simp}
open Theta.Site (simplexMap)

namespace Arc
variable {p : Map X Y} {a b c : X.obj 0} {u v : X.obj 1} {i : Fin 2}

def atEnd {X : Simp} (u : X.obj 1) (i : Fin 2) := X.act (const i 0) u

theorem constant (a : X.obj 0) (i) : atEnd (X.constant a 1) i = a :=
  (X.constant_natural _ _).trans (X.constant_zero _)

theorem natural (p : Map X Y) (u : X.obj 1) (i) :
    p.app (atEnd u i) = atEnd (p.app u) i := p.natural _ _

theorem same (u : X.obj 1) : X.cls (atEnd u 0) = X.cls (atEnd u 1) :=
  Quotient.sound (Components.Path.step (G := X.edges) ⟨u,rfl,rfl⟩)

def Still (p : Map X Y) (u : X.obj 1) := ∃ z, p.app u = Y.constant z 1

theorem Still.atEnd (h : Still p u) (i) : p.app u = Y.constant (p.app (Arc.atEnd u i)) 1 := by
  obtain ⟨z,e⟩ := h
  rw [natural,e,constant]

theorem Still.equal (h : Still p u) (i j) : p.app (Arc.atEnd u i) = p.app (Arc.atEnd u j) := by
  obtain ⟨z,e⟩ := h
  rw [natural,natural,e,constant,constant]

def graph (p : Map X Y) : Components.Graph (X.obj 0) where
  edge a b := ∃ u, atEnd u 0 = a ∧ atEnd u 1 = b ∧ Still p u
  deg a := ⟨X.constant a 1,constant _ _,constant _ _,_,p.natural _ _⟩

def Rel (p : Map X Y) := Components.Path (graph p)

namespace Rel

theorem refl (a : X.obj 0) : Rel p a a := .step ((graph p).deg a)
theorem symm (h : Rel p a b) : Rel p b a := .rev h
theorem trans (h : Rel p a b) (k : Rel p b c) : Rel p a c := .concat h k
theorem of_eq (e : a = b) : Rel p a b := by cases e; exact refl _
theorem step (s : Still p u) (h : atEnd u 0 = a) (k : atEnd u 1 = b) : Rel p a b :=
  Components.Path.step ⟨u,h,k,s⟩

theorem fixed (h : Rel p a b) : p.app a = p.app b := by
  induction h with
  | step e =>
    obtain ⟨u,rfl,rfl,t⟩ := e
    exact t.equal 0 1
  | rev _ e => exact e.symm
  | concat _ _ e f => exact e.trans f

theorem components (h : Rel p a b) : X.cls a = X.cls b :=
  Quotient.sound (h.map id (by
    rintro _ _ ⟨u,rfl,rfl,t⟩
    exact ⟨u,rfl,rfl⟩))

end Rel
end Arc
end WeakUnits.Pasting
