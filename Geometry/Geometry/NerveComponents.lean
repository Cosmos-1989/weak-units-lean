module
public import Geometry.LargeDiagrams
public import Mathlib.AlgebraicTopology.SimplicialSet.PiZero

@[expose] public section

/-! # Components of single simplicial spaces under the nerve identification -/

namespace WeakUnits.Geometry.Large
open CategoryTheory Opposite Tamsamani SSet
open scoped Simplicial
noncomputable section
universe u
variable {A B : Space.{u} 0}

theorem edge_components (x y : A.pt () 0) :
    (edges A ()).edge x y ↔ π₀Rel (X := nerve A) x y := by
  have s (z : A.pt () 1) : atVertex A 0 z = (nerve A).δ 1 z := by
    change _ = (nerve A).map (SimplexCategory.δ 1).op z
    rw [SimplexCategory.δ_one_eq_const]
    rfl
  have t (z : A.pt () 1) : atVertex A 1 z = (nerve A).δ 0 z := by
    change _ = (nerve A).map (SimplexCategory.δ 0).op z
    rw [SimplexCategory.δ_zero_eq_const]
    rfl
  constructor
  · rintro ⟨z,a,b⟩
    exact ⟨Edge.mk z ((s z).symm.trans a) ((t z).symm.trans b)⟩
  rintro ⟨e⟩
  exact ⟨e.edge,(s _).trans e.src_eq,(t _).trans e.tgt_eq⟩

def componentEquiv (A : Space.{u} 0) : Pc A () ≃ π₀ (nerve A) where
  toFun := Quotient.lift (fun x => π₀.mk (X := nerve A) x) (by
    intro x y h
    change WeakUnits.Components.Path _ x y at h
    induction h with
    | step e => exact π₀.sound ((edge_components _ _).mp e).some
    | rev _ ih => exact ih.symm
    | concat _ _ h g => exact h.trans g)
  invFun := π₀.lift (fun x => cls (n := 0) A (p := ()) x)
    (fun _ _ e => Quotient.sound (WeakUnits.Components.Path.step
      ((edge_components _ _).mpr ⟨e⟩)))
  left_inv x := Quotient.inductionOn x fun _ => rfl
  right_inv x := π₀.rec (fun _ => rfl) x

theorem component_natural (f : Tamsamani.Hom A B) (x : Pc A ()) :
    componentEquiv B (pcMap f () x) = mapπ₀ (induced f) (componentEquiv A x) :=
  Quotient.inductionOn x fun _ => rfl

end
end WeakUnits.Geometry.Large
