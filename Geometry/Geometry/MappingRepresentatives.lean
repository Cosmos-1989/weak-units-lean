module
public import Geometry.ComponentClasses

@[expose] public section

/-! # Representing vertices of the internal hom by actual arrows -/

namespace WeakUnits.Geometry.Small
open CategoryTheory Opposite
open scoped Simplicial
open SSet
noncomputable section
variable {K L M : SSet.{0}} {X Y : Pasting.Simp} {n k : ℕ}

open MonoidalClosed
theorem vertex_surjective (t : (Mapping K L) _⦋0⦌) : ∃ f : K ⟶ L, vertexMap f = t := by
  let y : (Pasting.functions (fromSet K) (fromSet L)).obj 0 := t
  refine ⟨rebuild (Theta.DiscreteTarget.bare y),?_⟩
  change Theta.DiscreteTarget.point (Theta.DiscreteTarget.bare y) = y
  apply Pasting.Map.ext
  intro m x
  have e : x.2 = Pasting.Arrow.drop m := Pasting.Arrow.ext fun _ h =>
    Nat.eq_zero_of_le_zero (x.2.bound _ h)
  exact congrArg (fun v => y.app (m := m) (x.1,v)) e.symm

theorem represented_surjective (t : ((ihom K).obj L) _⦋0⦌) : ∃ f : K ⟶ L, represented f = t := by
  obtain ⟨f,e⟩ := vertex_surjective ((internal K L).inv.app (op ⦋0⦌) t)
  refine ⟨f,?_⟩
  unfold represented
  rw [e]
  exact compare_vertex (internal K L).inv_hom_id t

theorem class_exists (t : π₀ ((ihom K).obj L)) :
    ∃ f : K ⟶ L, π₀.mk (X := (ihom K).obj L) (represented f) = t := by
  induction t with
  | mk x =>
    obtain ⟨f,rfl⟩ := represented_surjective x
    exact ⟨f,rfl⟩

end
end WeakUnits.Geometry.Small
