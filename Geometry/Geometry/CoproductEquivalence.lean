module
public import Geometry.CompleteSmallFamilies

@[expose] public section

/-! # Coproducts of arbitrary families of equivalences of complete diagrams -/

namespace WeakUnits.Geometry.Sites.MarkedCompletion
open CategoryTheory Opposite Limits
open scoped Simplicial
open Theta Theta.Site Theta.Positive
open Theta.Positive.Assembly
noncomputable section
variable {n : ℕ} {I J : Type} {C : Theta.Cat}

namespace Families
open Explicit
variable {X Y : I → Full (theta n)}

theorem sum_weak (f : ∀ i, X i ⟶ Y i) (k : ∀ i, Complete (X i)) (l : ∀ i, Complete (Y i))
    (w : ∀ i, pointwise _ (f i)) :
    pointwise _ (Limits.Sigma.map (g := X) (f := Y) f) := by
  obtain ⟨U,rfl⟩ := lift_family X
  obtain ⟨V,rfl⟩ := lift_family Y
  have h := (Iso.eq_inv_comp _).mpr (sum_map (U := U) (V := V) f)
  rw [h]
  refine pointwise_comp (pointwise_iso (sumIso U).symm)
    (pointwise_comp ?_ (pointwise_iso (sumIso V)))
  intro x
  apply (Small.weak_iff _).mpr
  apply Pasting.KanTest.of_equiv
  exact Pasting.Families.add_equiv (E := fun i => (U i).obj x.unop)
    (F := fun i => (V i).obj x.unop) (f := fun i => (readMap (f i)).val x.unop)
    (fun i => (pointwise_fibrant (f i) (k i).1 (l i).1).mp (w i) x.unop)
    (fun i => object_kan ((fibrant_iff _).mp (k i).1) _)
    (fun i => object_kan ((fibrant_iff _).mp (l i).1) _)

theorem sum_inverse (f : ∀ i, X i ⟶ Y i) (k : ∀ i, Complete (X i)) (l : ∀ i, Complete (Y i))
    (w : ∀ i, pointwise _ (f i)) :
    ∃ g, pointwise _ g ∧ Inverse (Limits.Sigma.map (g := X) (f := Y) f) g :=
  inverse (sums k).1 (sums l).1 _ (sum_weak f k l w)

end Families

end
end WeakUnits.Geometry.Sites.MarkedCompletion
