module
public import Geometry.QuasiProductLocalization
public import Geometry.WeakExtensionCriterion

@[expose] public section

/-! # The product theorem for arbitrary infinity-categorical localizations -/
namespace WeakUnits.Geometry.Joyal.Marked
open CategoryTheory Opposite SSet MonoidalCategory MonoidalClosed
open scoped Simplicial
noncomputable section
universe u
open SimplicialHo (Related diagrams atBit interval)
variable {X A Y B T : SSet.{u}} {W : X _⦋1⦌ → Prop} {V : Y _⦋1⦌ → Prop}
    {i : X ⟶ A} {j : Y ⟶ B}
theorem IsLocalization.factor_product (a : IsLocalization W i) (b : IsLocalization V j)
    (w : Reflexive W) (v : Reflexive V) [T.Quasicategory]
    {f : X ⊗ Y ⟶ T} (h : Inverts (boxes W V) f) :
    ∃ g : A ⊗ B ⟶ T, Related ((i ⊗ₘ j) ≫ g) f := by
  let _ := quasi V T
  obtain ⟨m,r,t⟩ := (factors_box w v f).mp h
  obtain ⟨n,s⟩ := a.factor t
  obtain ⟨p,q⟩ := (localization_iff.mp b).lift_family n
  have k := related_post ((related_pre q i).trans s) (inclusion V T)
  rw [Category.assoc,Category.assoc,restrict_inclusion,r] at k
  refine ⟨untranspose p,uncurry_equivalence ?_⟩
  rw [transpose_box,transpose_back]
  exact k

/-- No hypothesis on injectivity of the two localization maps is needed. -/
theorem IsLocalization.product (a : IsLocalization W i) (b : IsLocalization V j)
    (w : Reflexive W) (v : Reflexive V) :
    IsLocalization (boxes W V) (i ⊗ₘ j) := by
  let _ := a.target
  let _ := b.target
  exact localization_iff.mpr ⟨product_quasi _ _,a.arrows.product b.arrows,
    a.factor_product b w v,a.unique_product b⟩

theorem product_universal (a : IsLocalization W i) (b : IsLocalization V j)
    (w : Reflexive W) (v : Reflexive V) (T : SSet.{u}) [T.Quasicategory] :
    SimplicialHo.Categorical (restrict (a.arrows.product b.arrows) T) :=
  (a.product b w v).universal T

end
end WeakUnits.Geometry.Joyal.Marked
