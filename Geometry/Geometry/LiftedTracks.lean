module
public import Geometry.CocycleCharts
public import Geometry.LoopActions
public import Mathlib.Topology.Homotopy.Lifting

@[expose] public section

/-! # Multiplicative displacements of lifted paths and homotopy invariance -/

namespace WeakUnits.Geometry
open CategoryTheory Opposite
open scoped Simplicial

noncomputable section

open SSet Convexity
open scoped BigOperators

namespace Holonomy

variable {G : Type} [Group G] {m n k : ℕ}

open Pasting
open Theta.Strings (endpoints arrow_ext)
open scoped unitInterval

variable {X Y Z : Pasting.Simp}

variable {A B : Type} [TopologicalSpace A] [TopologicalSpace B]
    {x y z : A} {f : C(A,Orbit G)} {g h : G}

/-- A path in the domain whose detected path has the stated lift. -/
def Carries (f : C(A,Orbit G)) (x y : A) (g : G) :=
  ∃ p : Path x y, ∃ r : Path (mark (1 : G)) (mark g), ∀ t : I, proj (r t) = f (p t)

theorem Carries.shift (e : Carries f x y g) (a : G) :
    ∃ p : Path x y, ∃ r : Path (mark a) (mark (a * g)), ∀ t : I, proj (r t) = f (p t) := by
  obtain ⟨p,r,l⟩ := e
  refine ⟨p,(r.map (continuous_const_smul a)).cast (mark_one a).symm (mark_mul a g),fun t => ?_⟩
  exact (separated.map_smul a).trans (l t)

theorem Carries.reverse (e : Carries f x y g) : Carries f y x g⁻¹ := by
  have a := e.shift g⁻¹
  rw [inv_mul_cancel] at a
  obtain ⟨p,r,l⟩ := a
  exact ⟨p.symm,r.symm,fun t => l (unitInterval.symm t)⟩

theorem Carries.trans (a : Carries f x y g) (b : Carries f y z h) : Carries f x z (g * h) := by
  obtain ⟨p,r,l⟩ := a
  obtain ⟨q,s,m⟩ := b.shift g
  refine ⟨p.trans q,r.trans s,fun t => ?_⟩
  rw [Path.trans_apply,Path.trans_apply]
  split
  · exact l _
  exact m _

theorem Carries.closed (e : Carries f x x g)
    (trivial : ∀ u : FundamentalGroup A x, FundamentalGroup.map f x u = 1) : g = 1 := by
  obtain ⟨p,r,l⟩ := e
  let u := FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p)
  have hp : Path.Homotopic.Quotient.mk (p.map f.continuous) =
      Path.Homotopic.Quotient.refl (f x) :=
    congrArg End.asHom (trivial u)
  let v : (proj (G := G)) ⁻¹' {f x} :=
    ⟨mark 1,by change proj _ = f x; simpa only [r.source,p.source] using l 0⟩
  have h := cover.monodromy_eq_apply_one (γ := p.map f.continuous) (e := v)
    (Γ := r.toContinuousMap) (funext l) r.source
  rw [hp,cover.monodromy_refl] at h
  exact mark_injective (r.target.symm.trans h.symm)

end Holonomy

end
end WeakUnits.Geometry
