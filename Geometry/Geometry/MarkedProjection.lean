module
public import Geometry.MarkedSubspaces
public import Geometry.DiscreteRealization

@[expose] public section

/-! # Projection onto the marked components and transport through charts -/

namespace WeakUnits.Geometry
open CategoryTheory Opposite
open scoped Simplicial

noncomputable section

open Theta Theta.Site Theta.Positive
open Pasting (HEquiv)
open ComponentsOfSpace

namespace MarkedSpace
open Disks (globes rectMarks rectDerived)
variable {C : Theta.Cat} {W : Wide C} {B : Collapses C} {P : Positive.Space W}
    {n : ℕ}

section Change
variable {X Y : Pasting.Simp} {D E : Type*} [TopologicalSpace D] [TopologicalSpace E]
    (e : space X ≃ₜ D) (d : space Y ≃ₜ E) (f : Pasting.Map X Y)

def via : C(D,E) :=
  (d.toContinuousMap.comp (realize f).hom).comp e.symm.toContinuousMap

theorem via_apply (x) : via e d f (e x) = d (realize f x) := by
  change d (realize f (e.symm (e x))) = _
  rw [e.symm_apply_apply]

def IsEquivalence (g : C(D,E)) : Prop :=
  ∃ h : ContinuousMap.HomotopyEquiv D E, h.toFun = g

theorem via_equiv (h : HEquiv f) : IsEquivalence (via e d f) := by
  obtain ⟨u,p⟩ := of_hequiv h
  refine ⟨(e.symm.toHomotopyEquiv.trans u).trans d.toHomotopyEquiv,?_⟩
  apply ContinuousMap.ext
  intro z
  exact congrArg d (ContinuousMap.congr_fun p (e.symm z))

theorem square {U V : Pasting.Simp} (i : Pasting.Map X U) (j : Pasting.Map Y V)
    (g : Pasting.Map U V) (p : f.thenMap j = i.thenMap g) (z : space X) :
    realize j (realize f z) = realize g (realize i z) := by
  have w := (realize_comp f j).symm.trans ((congrArg realize p).trans (realize_comp i g))
  exact ConcreteCategory.congr_hom w z
end Change

variable {Q : Positive.Space (site n)} (A : Marking (globes n) Q) (T : Pre (theta n))

def project : C(space ((Realization.realize A).maps T), strict A T) :=
  (strictChart A T).toContinuousMap.comp (realize (Realization.project A T)).hom

theorem universal (k : Outer.CompleteSegal T) : Fibrewise.Universal (project A T) :=
  ((Fibrewise.split (p := Realization.project A T) (Realization.lifting A k)).post
    (strictChart A T) (q := project A T) (fun _ => rfl)).universal

theorem projection_equiv (k : Outer.CompleteSegal T) : IsEquivalence (project A T) := by
  obtain ⟨e,p⟩ := of_hequiv (HEquiv.of_trivial (Realization.lifting A k))
  refine ⟨e.trans (strictChart A T).toHomotopyEquiv,?_⟩
  apply ContinuousMap.ext
  intro x
  exact congrArg (strictChart A T) (ContinuousMap.congr_fun p x)

end MarkedSpace
end
end WeakUnits.Geometry
