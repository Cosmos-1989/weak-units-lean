module
public import Geometry.NamedDeformation
public import Geometry.BoundaryCells

@[expose] public section

/-! # Discrete reductions with a specified inclusion of the cell set -/

namespace WeakUnits.Geometry
open CategoryTheory Opposite
open scoped Simplicial unitInterval
noncomputable section
open ComponentsOfSpace

namespace Fibrewise
variable {J A : Type} [TopologicalSpace A]

def points (J : Type) : TopCat := @TopCat.of J ⊥
instance (J : Type) : DiscreteTopology (points J) := ⟨rfl⟩

/-- The inverse direction is prescribed before the deformation is found. -/
def ReducesTo (v : J → A) : Prop :=
  ∃ p : C(A, points J), ∃ s : Splitting p, ∀ j : J, s.sectionMap j = v j

theorem ReducesTo.universal {v : J → A} (h : ReducesTo v) :
    ∃ p : C(A, points J), Universal p ∧ ∀ j : J, p (v j) = j := by
  obtain ⟨p,s,e⟩ := h
  exact ⟨p,s.universal,fun j => (congrArg p (e j)).symm.trans (s.right j)⟩

theorem ReducesTo.move {v : J → A} (h : ReducesTo v) :
    ∃ (p : C(A, points J)) (s : Splitting p), Universal p ∧
      (∀ j : J, p (v j) = j) ∧ (∀ y, s.move y 0 = v (p y)) ∧
        (∀ y, s.move y 1 = y) ∧ (∀ y t, p (s.move y t) = p y) ∧
          ∀ j t, s.move (v j) t = v j := by
  obtain ⟨p,s,e⟩ := h
  refine ⟨p,s,s.universal,fun j => (congrArg p (e j)).symm.trans (s.right j),
    fun y => (s.start y).trans (e _),s.finish,s.over,?_⟩
  intro j t
  rw [← e j]
  exact s.fixed _ t

theorem of_vertices {X : Pasting.Simp} (k : Pasting.Truncated X) (v : J → X.obj 0)
    (b : Function.Bijective (fun j => X.cls (v j))) (e : space X ≃ₜ A) :
    ReducesTo (fun j => e (vertex X (v j))) := by
  let f : points J ≃ₜ labels X := Equiv.toHomeomorphOfDiscrete (Equiv.ofBijective _ b)
  obtain ⟨s,r⟩ := fixed_labels k v b
  let p := (f.symm.toContinuousMap.comp (label X)).comp e.symm.toContinuousMap
  let d : Splitting p := (s.pre e.symm).post f.symm (fun _ => rfl)
  exact ⟨p,d,fun j => congrArg e (r j)⟩

end Fibrewise

end
end WeakUnits.Geometry
