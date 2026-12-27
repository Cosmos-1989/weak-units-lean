module
public import Geometry.RealizedComponents
public import Geometry.UniversalDeformation

@[expose] public section

/-! # Realization of a discrete simplicial set and the component projection -/

namespace WeakUnits.Geometry
open CategoryTheory Opposite
open scoped Simplicial

noncomputable section

open SSet Convexity
open scoped BigOperators

open scoped unitInterval
open Pasting
variable {m n : ℕ} {X Y : Pasting.Simp} {B : TopCat.{0}}

namespace ComponentsOfSpace

variable (A : TopCat.{0}) [DiscreteTopology A]

def coordinates : Pasting.Map (discrete A) (singular A) where
  app {n} a := (A.toSSetObjEquiv (op ⦋n⦌)).symm (ContinuousMap.const _ a)
  natural _ _ := rfl

omit [DiscreteTopology A] in
theorem discrete_value (a : A) (p : Point n) :
    atSimplex (discrete A) a p = vertex (discrete A) a := by
  refine (atSimplex_act (Pasting.Arrow.drop n) (X := discrete A) a p).trans ?_
  exact congrArg (atSimplex (discrete A) a) (Subsingleton.elim _ _)

def discreteHomeo : space (discrete A) ≃ₜ A where
  toFun := (adj _ _ (coordinates A)).hom
  invFun := vertex (discrete A)
  left_inv x := by
    obtain ⟨n,s,p,rfl⟩ := simplex_surjective x
    change vertex (discrete A) (adj _ _ (coordinates A) _) = _
    rw [atSimplex_adj]
    exact (discrete_value A s p).symm
  right_inv a := atSimplex_adj (coordinates A) a _
  continuous_toFun := (adj _ _ _).hom.continuous
  continuous_invFun := continuous_of_discreteTopology

theorem discrete_apply (a : A) (p : Point n) :
    discreteHomeo A (atSimplex (discrete A) a p) = a :=
  atSimplex_adj (coordinates A) a p

theorem quotient_value (x : space X) :
    discreteHomeo (labels X) (realize X.quotient x) = label X x := by
  obtain ⟨n,s,p,rfl⟩ := simplex_surjective x
  rw [atSimplex_map,value]
  exact discrete_apply (labels X) _ _

end ComponentsOfSpace

namespace Fibrewise.Splitting
variable {A D E : Type*} [TopologicalSpace A] [TopologicalSpace D] [TopologicalSpace E]

def post {p : C(A,D)} (s : Fibrewise.Splitting p) (e : D ≃ₜ E) {q : C(A,E)}
    (h : ∀ x, e (p x) = q x) : Fibrewise.Splitting q where
  sectionMap := s.sectionMap.comp e.symm.toContinuousMap
  right y := by
    rw [← h]
    change e (p (s.sectionMap (e.symm y))) = _
    rw [s.right,e.apply_symm_apply]
  move := s.move
  start x := by
    rw [s.start,← h]
    exact congrArg s.sectionMap (e.symm_apply_apply _).symm
  finish := s.finish
  over x t := by rw [← h,← h,s.over]
  fixed y t := s.fixed _ t

theorem universal {p : C(A,D)} (s : Fibrewise.Splitting p) : Fibrewise.Universal p :=
  ⟨⟨s⟩,s.contractible,fun b => s.lifts_contractible b,fun b => ⟨s.reindex b⟩⟩

end Fibrewise.Splitting

namespace ComponentsOfSpace

def deformation (h : Truncated X) : Fibrewise.Splitting (label X) :=
  (Fibrewise.split (p := X.quotient) h).post (discreteHomeo (labels X)) quotient_value

theorem projection (h : Truncated X) : Fibrewise.Universal (label X) :=
  (deformation h).universal

end ComponentsOfSpace

end
end WeakUnits.Geometry
