module
public import Geometry.GroupSquares

@[expose] public section

/-! # Detecting isomorphisms of groups on either side of a comparison square -/

namespace WeakUnits.Geometry.GridBoundary
open CategoryTheory Opposite
open scoped Simplicial
noncomputable section
open Theta Theta.Site Theta.Positive Theta.Positive.Rect
open Theta.Direct.Grid Theta.Direct.Grid.Fibres
open RecognitionTest.LabelMap (weakHomotopy weak_of_equivalence)
variable {n m k : ℕ} {X Y : Pre (theta n)} {U V : Pre (product n)}

open scoped Topology Topology.Homotopy
open Function (Bijective)
variable {A B C D : Type*} [TopologicalSpace A] [TopologicalSpace B]
  [TopologicalSpace C] [TopologicalSpace D]
  {f : C(A,B)} {g : C(C,D)} {p : C(A,C)} {q : C(B,D)}

omit [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace C] [TopologicalSpace D] in
private theorem detect {f : A → B} {g : C → D} {p : A → C} {q : B → D}
    (h : ∀ a, q (f a) = g (p a)) (u : Bijective p) (v : Bijective q) :
    Bijective f ↔ Bijective g := by
  have e : q ∘ f = g ∘ p := funext h
  rw [← Bijective.of_comp_iff' v f,e,Bijective.of_comp_iff _ u]

private theorem transport_bijective (n : ℕ) {x y : D} (e : x = y) :
    Bijective (atBase n e) := by
  subst y
  exact Function.bijective_id

structure Detects (f : C(A,B)) (g : C(C,D)) (p : C(A,C)) : Prop where
  components : Bijective (Based.components f) ↔ Bijective (Based.components g)
  groups : ∀ (n : ℕ) (a : A), Bijective (Based.action (Fin (n+1)) f a) ↔
    Bijective (Based.action (Fin (n+1)) g (p a))

theorem Commutes.detects (s : Commutes f g p q)
    (a : ∃ i : ContinuousMap.HomotopyEquiv A C, i.toFun = p)
    (b : ∃ j : ContinuousMap.HomotopyEquiv B D, j.toFun = q) :
    Detects f g p := by
  obtain ⟨i,rfl⟩ := a
  obtain ⟨j,rfl⟩ := b
  refine ⟨detect s.components (Based.componentIso i).bijective (Based.componentIso j).bijective,?_⟩
  intro n x
  exact detect (p := Based.action (Fin (n+1)) i.toFun x)
    (q := atBase n (s.maps x) ∘ Based.action (Fin (n+1)) j.toFun (f x)) (s.groups n x)
    (Based.bijective _ i x) ((transport_bijective _ _).comp (Based.bijective _ j _))

end
end WeakUnits.Geometry.GridBoundary
