module
public import Geometry.MarkedCategoryProduct

@[expose] public section

/-! # Objectwise weak comparisons give equivalences of bifunctors into quasicategories -/
namespace WeakUnits.Geometry.Joyal.Nerves
open CategoryTheory Opposite MonoidalCategory
open scoped Simplicial
open Joyal.Marked
open SimplicialHo (Related diagrams)
noncomputable section
variable {C D E : Type 1} [Category.{0} C] [Category.{0} D] [Category.{0} E]
    {W : MorphismProperty C} {V : MorphismProperty D} {U : MorphismProperty E}
    {A B T : SSet.{1}} {i : nerve C ⟶ A} {j : nerve D ⟶ B}
open WeakUnits.Geometry.Localization (cylinderMap cylinder_arrow cylinder_start cylinder_end)
open Joyal.Prism (Good atPoint)
variable {l : nerve E ⟶ T} [T.Quasicategory]
theorem equivalent {F G : C ⥤ E} (t : F ⟶ G)
    (w : ∀ x, U (t.app x)) (d : Inverts (mark U) l) :
    Related (nerveMap F ≫ l) (nerveMap G ≫ l) := by
  have k : Good (cylinderMap t ≫ l) := by
    intro y
    obtain ⟨x,rfl⟩ := nerveEquiv.symm.surjective y
    have e : atPoint (cylinderMap t ≫ l) (nerveEquiv.symm x) =
        l.app (op ⦋1⦌) (ComposableArrows.mk₁ (t.app x)) :=
      congrArg (l.app (op ⦋1⦌)) (cylinder_arrow t x)
    rw [e]
    exact d _ (w x)
  have r := Inv.related _ k
  rw [← Category.assoc,← Category.assoc,cylinder_start,cylinder_end] at r
  exact r

theorem equivalent_product {F G : C × D ⥤ E} (t : F ⟶ G)
    (w : ∀ x, U (t.app x)) (d : Inverts (mark U) l) :
    Related (evaluate F ≫ l) (evaluate G ≫ l) := by
  rw [evaluate,evaluate,Category.assoc,Category.assoc]
  exact related_pre (equivalent t w d) _

theorem compare_lifts {F G : C × D ⥤ E} (t : F ⟶ G)
    (w : ∀ x, U (t.app x)) (d : Inverts (mark U) l)
    (a : IsLocalization (mark W) i) (b : IsLocalization (mark V) j)
    {p q : A ⊗ B ⟶ T}
    (r : Related ((i ⊗ₘ j) ≫ p) (evaluate F ≫ l))
    (s : Related ((i ⊗ₘ j) ≫ q) (evaluate G ≫ l)) :
    Related p q :=
  a.unique_product b ((r.trans (equivalent_product t w d)).trans s.symm)

end
end WeakUnits.Geometry.Joyal.Nerves
