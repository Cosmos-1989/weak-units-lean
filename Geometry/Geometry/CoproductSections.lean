module
public import Geometry.PushoutPresheaves
public import Mathlib.CategoryTheory.Limits.Types.Colimits

@[expose] public section

/-! # The two legs of a binary coproduct cover every simplex at every shape -/

namespace WeakUnits.Geometry.Sites
open CategoryTheory Opposite Limits
open scoped Simplicial
noncomputable section
open Theta Theta.Site
variable {C : Theta.Cat} {F G H K L : Full C} {X Y Z R : Pre C}
variable {a : F ⟶ G} {b : F ⟶ H} {c : G ⟶ K} {d : H ⟶ K}

theorem sum_cover (F G : Full C) (x : (Shape C)ᵒᵖ) (m : SimplexCategoryᵒᵖ)
    (u : ((F ⨿ G).obj x).obj m) :
    (∃ v, ((coprod.inl (X := F) (Y := G)).app x).app m v = u) ∨
      ∃ v, ((coprod.inr (X := F) (Y := G)).app x).app m v = u := by
  let E := (evaluation (Shape C)ᵒᵖ SSet.{0}).obj x ⋙
    (evaluation SimplexCategoryᵒᵖ (Type 0)).obj m
  have h := isColimitOfPreserves E (colimit.isColimit (pair F G))
  obtain ⟨⟨i⟩,v,e⟩ := Limits.Types.jointly_surjective_of_isColimit h u
  cases i
  · exact .inl ⟨v,e⟩
  exact .inr ⟨v,e⟩

theorem coprod_mono (a : F ⟶ H) (b : G ⟶ H)
    (p : CategoryTheory.Mono a) (q : CategoryTheory.Mono b)
    (disjoint : ∀ x m u v, (a.app x).app m u ≠ (b.app x).app m v) :
    CategoryTheory.Mono (coprod.desc a b) := by
  simp only [NatTrans.mono_iff_mono_app,mono_iff_injective] at p q ⊢
  intro x m u v e
  rcases sum_cover F G x m u with ⟨s,rfl⟩|⟨s,rfl⟩ <;>
    rcases sum_cover F G x m v with ⟨t,rfl⟩|⟨t,rfl⟩
  · simp only [← ConcreteCategory.comp_apply,← NatTrans.comp_app,coprod.inl_desc] at e
    exact congrArg _ (p x m e)
  · simp only [← ConcreteCategory.comp_apply,← NatTrans.comp_app,coprod.inl_desc,coprod.inr_desc] at e
    exact False.elim (disjoint x m _ _ e)
  · simp only [← ConcreteCategory.comp_apply,← NatTrans.comp_app,coprod.inl_desc,coprod.inr_desc] at e
    exact False.elim (disjoint x m _ _ e.symm)
  simp only [← ConcreteCategory.comp_apply,← NatTrans.comp_app,coprod.inr_desc] at e
  exact congrArg _ (q x m e)

end
end WeakUnits.Geometry.Sites
