module
public import Geometry.VertexPreimage

@[expose] public section

/-! # Zero truncation of a fibre selected by a point in a discrete base -/

namespace WeakUnits.Geometry.Sites.Skeleton
open CategoryTheory Opposite Limits
open scoped Simplicial
open Theta Theta.Site
noncomputable section
variable {C D : Theta.Cat} {F G : Full C} {T U : Full D} {K L : SSet.{0}}
  {i : Theta.Fun D C}
variable {n : ℕ}

namespace Vertex
variable {X Y A B : SSet.{0}} {f : X ⟶ Y} {a : X ⟶ A} {b : Y ⟶ B} {g : A ⟶ B}
  {R : Type}

theorem discrete_test (e : A ≅ Small.discrete R) (q : X ⟶ A) (p : A _⦋0⦌)
    (j : SimplexCategoryᵒᵖ) (x : X.obj j) :
    x ∈ (fibre q p).obj j ↔ (q ≫ e.hom).app j x = e.hom.app (op ⦋0⦌) p := by
  rw [GlobeBoundary.mem_vertex]
  have h := ConcreteCategory.congr_hom
    (NatTrans.congr_app (SSet.const_comp (X := X) p e.hom) j) x
  exact ⟨fun w => (congrArg (e.hom.app j) w).trans h,fun w =>
    (e.app j).toEquiv.injective (w.trans h.symm)⟩

theorem discrete_zero (e : A ≅ Small.discrete R) (q : X ⟶ A) (p : A _⦋0⦌)
    (h : Small.ZeroType X) : Small.ZeroType (fibre q p : SSet) := by
  let u := Small.part (fibre q p)
  let φ : Pasting.Map (fromSet X) (Pasting.discrete R) := extract (q ≫ e.hom)
  have k : Pasting.ComponentsOf.Closed u := by
    intro l m s t v hs
    apply (discrete_test e q p _ _).mpr
    exact (φ.descend_eq t).symm.trans ((congrArg φ.descend v.symm).trans
      ((φ.descend_eq s).trans ((discrete_test e q p _ _).mp hs)))
  exact (Small.zero_iff _).mpr (Pasting.Fillers.union_zero k ((Small.zero_iff _).mp h))

theorem after_base_change (w : IsPullback f a b g) (e : A ≅ Small.discrete R)
    (p : A _⦋0⦌) (h : Small.ZeroType X) :
    Small.ZeroType (fibre b (g.app _ p) : SSet) :=
  zero_iso (baseChange w p) (discrete_zero e a p h)

end Vertex

end
end WeakUnits.Geometry.Sites.Skeleton
