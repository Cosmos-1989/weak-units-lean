module
public import Geometry.InvertingQuasicategories

@[expose] public section

/-! # The full functor quasicategory universal property from extension and uniqueness -/

namespace WeakUnits.Geometry.Joyal
open CategoryTheory Opposite SSet MonoidalCategory MonoidalClosed
open scoped Simplicial
noncomputable section
universe u
open SimplicialHo (Related Inverses Categorical Pair diagrams pointIn)
variable {K L X Y Z T : SSet.{u}}

namespace Marked
variable {W : X _⦋1⦌ → Prop} {i : X ⟶ Y}

/-- Exact factorization and essential uniqueness for every quasicategory target. -/
structure ExtensionTest (W : X _⦋1⦌ → Prop) (i : X ⟶ Y) : Prop where
  target : Y.Quasicategory
  arrows : Inverts W i
  extend : ∀ {T : SSet.{u}} [T.Quasicategory] (f : X ⟶ T), Inverts W f →
    ∃ g : Y ⟶ T, i ≫ g = f
  unique : ∀ {T : SSet.{u}} [T.Quasicategory] {f g : Y ⟶ T},
    i ≫ f = i ≫ g → Related f g

/-- Restriction identifies the entire diagram quasicategory with the full subcategory
of diagrams that invert the prescribed arrows. -/
structure IsLocalization (W : X _⦋1⦌ → Prop) (i : X ⟶ Y) : Prop where
  target : Y.Quasicategory
  arrows : Inverts W i
  universal : ∀ (T : SSet.{u}) [T.Quasicategory], Categorical (restrict arrows T)

namespace ExtensionTest
variable (h : ExtensionTest W i)
include h

theorem families [T.Quasicategory] (f : K ⟶ inverting W T) :
    ∃ g : K ⟶ diagrams Y T, g ≫ restrict h.arrows T = f := by
  have e : Inverts W (exchangeDiagrams (f ≫ inclusion W T)) :=
    (factors_iff _).mp ⟨f,rfl⟩
  obtain ⟨a,r⟩ := h.extend _ e
  refine ⟨exchangeDiagrams a,(cancel_mono (inclusion W T)).mp ?_⟩
  rw [Category.assoc,restrict_inclusion]
  apply exchange_inj
  rw [exchange_post,exchange_twice,r]

theorem reflects [T.Quasicategory] {f g : K ⟶ diagrams Y T}
    (e : f ≫ restrict h.arrows T = g ≫ restrict h.arrows T) : Related f g := by
  have r := congrArg (fun t => t ≫ inclusion W T) e
  rw [Category.assoc,Category.assoc,restrict_inclusion] at r
  have v := congrArg exchangeDiagrams r
  rw [exchange_post,exchange_post] at v
  have d := exchange_related (h.unique v)
  rwa [exchange_twice,exchange_twice] at d

theorem section_pair (T : SSet.{u}) [T.Quasicategory] :
    ∃ s : inverting W T ⟶ diagrams Y T, s ≫ restrict h.arrows T = 𝟙 _ ∧
      Pair (restrict h.arrows T) s := by
  obtain ⟨s,q⟩ := h.families (𝟙 (inverting W T))
  have a : Related (𝟙 (diagrams Y T)) (restrict h.arrows T ≫ s) := by
    apply h.reflects
    rw [Category.id_comp,Category.assoc,q,Category.comp_id]
  exact ⟨s,q,⟨a,by rw [q]; exact ⟨forgetBit _,rfl,rfl⟩⟩,inferInstance,quasi W T⟩

theorem localization : IsLocalization W i := by
  refine ⟨h.target,h.arrows,?_⟩
  intro T _
  obtain ⟨s,_,k⟩ := h.section_pair T
  exact k.toInverses.categorical

end ExtensionTest

end Marked
end
end WeakUnits.Geometry.Joyal
