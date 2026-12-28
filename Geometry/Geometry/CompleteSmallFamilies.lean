module
public import Geometry.CompleteFamilyComparison
public import WeakUnits.IndexedCoproducts

@[expose] public section

/-! # Arbitrary small sums and products in the complete target, including the empty family -/

namespace WeakUnits.Geometry.Sites.MarkedCompletion
open CategoryTheory Opposite Limits
open scoped Simplicial
open Theta Theta.Site Theta.Positive
open Theta.Positive.Assembly
noncomputable section
variable {n : ℕ} {I J : Type} {C : Theta.Cat}

namespace Families
variable {X Y : I → Full (theta n)}

theorem lift_family (X : I → Full C) : ∃ V : I → Pre C, Explicit.terms V = X :=
  ⟨fun i => read (X i),funext fun i => rebuild (X i)⟩

theorem sums (k : ∀ i, Complete (X i)) : Complete (∐ X) := by
  obtain ⟨V,rfl⟩ := lift_family X
  exact Family.complete_iso (Explicit.sumIso V) ((complete_iff _).mpr
    (Sums.complete_sum (Y := V) fun i => (complete_iff _).mp (k i)))

theorem products (k : ∀ i, Complete (X i)) : Complete (∏ᶜ X) := by
  obtain ⟨V,rfl⟩ := lift_family X
  exact Family.complete_iso (Explicit.prodIso V) ((complete_iff _).mpr
    (Assembly.complete (Y := V) fun i => (complete_iff _).mp (k i)))

theorem pointwise_iso {A B : Full C} (e : A ≅ B) : pointwise _ e.hom :=
  fun x => (Small.weak_iff _).mpr (Pasting.KanTest.of_equiv (point_iso e x.unop))

theorem pointwise_comp {A B D : Full C} {f : A ⟶ B} {g : B ⟶ D}
    (p : pointwise _ f) (q : pointwise _ g) : pointwise _ (f ≫ g) :=
  fun i => (Small.weak_iff _).mpr
    (Pasting.KanTest.comp ((Small.weak_iff _).mp (p i)) ((Small.weak_iff _).mp (q i)))

open Explicit in
theorem sum_map {U V : I → Pre C} (f : ∀ i, terms U i ⟶ terms V i) :
    (sumIso U).hom ≫ Limits.Sigma.map (g := terms U) (f := terms V) f =
      transform (Sums.casesMap (Y := U) (T := fullSum V)
        fun i => (readMap (f i)).thenMap (includeSum V i)) ≫ (sumIso V).hom := by
  apply sum_ext
  intro i
  rw [← Category.assoc,sum_injection,Sigma.ι_map,← sum_injection,← Category.assoc,← Category.assoc]
  rfl

end Families

end
end WeakUnits.Geometry.Sites.MarkedCompletion
