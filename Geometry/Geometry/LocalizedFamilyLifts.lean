module
public import Geometry.GeneralFactorization
public import Geometry.ReflectiveLocalization

@[expose] public section

/-! # Lifting arbitrary coherent families without a strict extension property -/
namespace WeakUnits.Geometry.Joyal.Marked
open CategoryTheory Opposite SSet MonoidalCategory MonoidalClosed
open scoped Simplicial
noncomputable section
universe u
open SimplicialHo (Related diagrams)
variable {X Y K T : SSet.{u}} {W : X _⦋1⦌ → Prop} {i : X ⟶ Y}
    [T.Quasicategory]
theorem IsLocalization.lift_family (a : IsLocalization W i)
    {f : K ⟶ diagrams X T} (e : ∀ z, selected W T (f.app (op ⦋0⦌) z)) :
    ∃ g : K ⟶ diagrams Y T, Related (g ≫ (pre i).app T) f := by
  have d : Inverts W (exchangeDiagrams f) :=
    (factors_iff _).mp ⟨fullLift f e,rfl⟩
  obtain ⟨v,h⟩ := a.factor d
  refine ⟨exchangeDiagrams v,Image.exchange_back ?_⟩
  rw [exchange_post,exchange_twice]
  exact h

theorem IsLocalization.unique_family (a : IsLocalization W i)
    {f g : K ⟶ diagrams Y T}
    (e : Related (f ≫ (pre i).app T) (g ≫ (pre i).app T)) : Related f g := by
  have h := exchange_related e
  rw [exchange_post,exchange_post] at h
  exact Image.exchange_back (a.uniqueness h)

end
end WeakUnits.Geometry.Joyal.Marked
