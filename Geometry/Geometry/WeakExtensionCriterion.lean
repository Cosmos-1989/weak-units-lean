module
public import Geometry.ProductMarkings
public import Geometry.EquivalentSquares

@[expose] public section

/-! # Factorization up to equivalence suffices for the full universal property -/
namespace WeakUnits.Geometry.Joyal.Marked
open CategoryTheory Opposite SSet MonoidalCategory MonoidalClosed
open scoped Simplicial
noncomputable section
universe u
open SimplicialHo (Related diagrams atBit interval)
variable {X A Y B T : SSet.{u}} {W : X _⦋1⦌ → Prop} {V : Y _⦋1⦌ → Prop}
    {i : X ⟶ A} {j : Y ⟶ B}
structure ExtensionUpTo (W : X _⦋1⦌ → Prop) (i : X ⟶ A) : Prop where
  target : A.Quasicategory
  arrows : Inverts W i
  extend : ∀ {T : SSet.{u}} [T.Quasicategory] {f : X ⟶ T},
    Inverts W f → ∃ g : A ⟶ T, Related (i ≫ g) f
  unique : ∀ {T : SSet.{u}} [T.Quasicategory] {f g : A ⟶ T},
    Related (i ≫ f) (i ≫ g) → Related f g

namespace ExtensionUpTo
variable (h : ExtensionUpTo W i)
include h

theorem lift_family [T.Quasicategory] (f : Y ⟶ inverting W T) :
    ∃ g : Y ⟶ diagrams A T, Related (g ≫ restrict h.arrows T) f := by
  have k : Inverts W (exchangeDiagrams (f ≫ inclusion W T)) :=
    (factors_iff _).mp ⟨f,rfl⟩
  obtain ⟨g,r⟩ := h.extend k
  refine ⟨exchangeDiagrams g,Image.full_related (P := selected W T) ?_⟩
  have s := exchange_related r
  rw [exchange_pre,exchange_twice] at s
  exact s

theorem cancel_family [T.Quasicategory] {f g : Y ⟶ diagrams A T}
    (r : Related (f ≫ restrict h.arrows T) (g ≫ restrict h.arrows T)) : Related f g := by
  have k := exchange_related (related_post r (inclusion W T))
  rw [Category.assoc,Category.assoc,restrict_inclusion,exchange_post,exchange_post] at k
  have s := exchange_related (h.unique k)
  rwa [exchange_twice,exchange_twice] at s

theorem localization : IsLocalization W i := by
  refine ⟨h.target,h.arrows,?_⟩
  intro T _
  let _ := quasi W T
  let r := restrict h.arrows T
  obtain ⟨s,e⟩ := h.lift_family (𝟙 (inverting W T))
  have t : Related (𝟙 (diagrams A T)) (r ≫ s) := by
    apply h.cancel_family
    have v := related_pre e.symm r
    rw [Category.comp_id] at v
    rw [Category.id_comp,Category.assoc]
    exact v
  exact (show SimplicialHo.Inverses r s from ⟨t,e.symm⟩).categorical

end ExtensionUpTo

theorem localization_iff : IsLocalization W i ↔ ExtensionUpTo W i :=
  ⟨fun a => ⟨a.target,a.arrows,a.factor,a.uniqueness⟩,ExtensionUpTo.localization⟩

end
end WeakUnits.Geometry.Joyal.Marked
