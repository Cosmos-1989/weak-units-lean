module
public import Geometry.FullImage

@[expose] public section

/-! # A reflective localization criterion for functor quasicategories -/

namespace WeakUnits.Geometry.Joyal
open CategoryTheory Opposite SSet MonoidalCategory MonoidalClosed
open scoped Simplicial
noncomputable section
universe u
open SimplicialHo (Related Inverses Categorical Pair diagrams pointIn Same interval bit atBit)
variable {X Y Z T K : SSet.{u}}
namespace Image
open Marked (Inverts IsLocalization inverting restrict inclusion)
variable {r : X ⟶ Y} {i : Y ⟶ X} {W : X _⦋1⦌ → Prop}


/-- It suffices to check agreement after reflection for single diagrams into
every quasicategory. Applying the test to functor categories also handles families. -/
structure Reflection (W : X _⦋1⦌ → Prop) (r : X ⟶ Y) (i : Y ⟶ X) : Prop where
  inverts : Inverts W r
  retract : Related (𝟙 Y) (i ≫ r)
  factors : ∀ {T : SSet.{u}} [T.Quasicategory] (f : X ⟶ T), Inverts W f →
    Related f (r ≫ i ≫ f)

theorem exchange_back {f g : K ⟶ diagrams X T}
    (h : Related (exchangeDiagrams f) (exchangeDiagrams g)) : Related f g := by
  have e := exchange_related h
  rwa [exchange_twice,exchange_twice] at e

namespace Reflection
variable (d : Reflection W r i)
include d

theorem pair (T : SSet.{u}) [T.Quasicategory] :
    Pair (restrict d.inverts T) (inclusion W T ≫ (pre i).app T) := by
  refine ⟨⟨?_,?_⟩,inferInstance,Marked.quasi W T⟩
  · rw [← Category.assoc,Marked.restrict_inclusion]
    apply exchange_back
    have h := related_post d.retract (exchangeDiagrams (𝟙 (diagrams Y T)))
    rw [Category.id_comp,Category.assoc] at h
    rw [← Category.id_comp ((pre r).app T),exchange_post,exchange_post]
    exact h
  apply full_related
  change Related (𝟙 (inverting W T) ≫ inclusion W T)
    (((inclusion W T ≫ (pre i).app T) ≫ restrict d.inverts T) ≫ inclusion W T)
  rw [Category.id_comp,Category.assoc,Marked.restrict_inclusion]
  apply exchange_back
  rw [exchange_post,exchange_post]
  exact d.factors _ ((Marked.factors_iff _).mp ⟨𝟙 _,Category.id_comp _⟩)

theorem localization [Y.Quasicategory] : IsLocalization W r :=
  ⟨inferInstance,d.inverts,fun T _ => (d.pair T).toInverses.categorical⟩

end Reflection

end Image
end
end WeakUnits.Geometry.Joyal
