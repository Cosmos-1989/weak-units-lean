module
public import Geometry.CircleCocycle
public import Mathlib.Topology.Homotopy.Lifting
public import Mathlib.Topology.Instances.ZMultiples

@[expose] public section

/-! # The shift of a lifted arc is invariant under relative homotopy -/

namespace WeakUnits.Geometry
open CategoryTheory Opposite
open scoped Simplicial

noncomputable section

open SSet Convexity
open scoped BigOperators

open scoped unitInterval
open Pasting
variable {m n : ℕ} {X Y : Pasting.Simp} {B : TopCat.{0}}

namespace IntegralPath
variable {J : Ordinary.Category.{0,0}} {a b c : J.Obj}


theorem cover : IsCoveringMap ((↑) : ℝ → Circle) := AddCircle.isCoveringMap_coe _

abbrev Fibre (x : Circle) := ((↑) : ℝ → Circle) ⁻¹' {x}

variable {u v w : Circle} {k l : ℝ}

def Shift (p : Path.Homotopic.Quotient u v) (k : ℝ) :=
  ∀ e : Fibre u, (cover.monodromy p e).val = e.val + k

namespace Shift
variable {p : Path.Homotopic.Quotient u v} {q : Path.Homotopic.Quotient v w}

theorem refl (u : Circle) : Shift (.refl u) 0 := by
  intro e
  rw [cover.monodromy_refl]
  simp

theorem trans (a : Shift p k) (b : Shift q l) : Shift (p.trans q) (k+l) := by
  intro e
  rw [cover.monodromy_trans_apply,b,a,add_assoc]

theorem symm (a : Shift p k) : Shift p.symm (-k) := by
  intro e
  have g := a (cover.monodromy p.symm e)
  rw [← cover.monodromy_trans_apply,p.symm_trans,cover.monodromy_refl] at g
  change e.val = _ at g
  linarith

theorem unique (a : Shift p k) (b : Shift p l) : k = l := by
  obtain ⟨x,hx⟩ := QuotientAddGroup.mk_surjective u
  let e : Fibre u := ⟨x,hx⟩
  exact add_left_cancel ((a e).symm.trans (b e))

end Shift

section
variable {Z : Type*} [TopologicalSpace Z] {r s t : Z} (f : C(Z,Circle))

theorem maps_trans (p : Path.Homotopic.Quotient r s) (q : Path.Homotopic.Quotient s t) :
    (p.trans q).map f = (p.map f).trans (q.map f) := by
  obtain ⟨p⟩ := p
  obtain ⟨q⟩ := q
  exact congrArg Path.Homotopic.Quotient.mk (p.map_trans q f.continuous)

theorem maps_symm (p : Path.Homotopic.Quotient r s) :
    p.symm.map f = (p.map f).symm := by
  obtain ⟨p⟩ := p
  rfl

end

end IntegralPath

end
end WeakUnits.Geometry
