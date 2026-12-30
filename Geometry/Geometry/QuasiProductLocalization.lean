module
public import Geometry.ProductDiagramEquivalences
public import Geometry.CurriedMarkings

@[expose] public section

/-! # Products of strict localization units classify separately inverting diagrams -/
namespace WeakUnits.Geometry.Joyal.Marked
open CategoryTheory Opposite SSet MonoidalCategory MonoidalClosed
open scoped Simplicial
noncomputable section
universe u
open SimplicialHo (Related diagrams atBit interval)
variable {X A Y B T : SSet.{u}} {W : X _⦋1⦌ → Prop} {V : Y _⦋1⦌ → Prop}
    {i : X ⟶ A} {j : Y ⟶ B}
theorem IsLocalization.unique_product (a : IsLocalization W i) (b : IsLocalization V j)
    [T.Quasicategory] {f g : A ⊗ B ⟶ T}
    (h : Related ((i ⊗ₘ j) ≫ f) ((i ⊗ₘ j) ≫ g)) : Related f g := by
  have r := transpose_related h
  rw [transpose_box,transpose_box] at r
  have s := exchange_related (a.uniqueness r)
  rw [exchange_post,exchange_post] at s
  have t := exchange_related (b.uniqueness s)
  rw [exchange_twice,exchange_twice] at t
  exact uncurry_equivalence t

theorem ExtensionTest.extend_product (a : ExtensionTest W i) (b : ExtensionTest V j)
    (w : Reflexive W) (v : Reflexive V) [T.Quasicategory]
    (f : X ⊗ Y ⟶ T) (h : Inverts (boxes W V) f) :
    ∃ g : A ⊗ B ⟶ T, (i ⊗ₘ j) ≫ g = f := by
  let _ := quasi V T
  obtain ⟨m,r,t⟩ := (factors_box w v f).mp h
  obtain ⟨n,s⟩ := a.extend m t
  obtain ⟨p,q⟩ := b.families n
  refine ⟨untranspose p, transpose_injective ?_⟩
  rw [transpose_box,transpose_back,← restrict_inclusion b.arrows,← Category.assoc p,q,
    ← Category.assoc,s,r]

theorem ExtensionTest.product (a : ExtensionTest W i) (b : ExtensionTest V j)
    (w : Reflexive W) (v : Reflexive V) : ExtensionTest (boxes W V) (i ⊗ₘ j) where
  target := by
    let _ := a.target
    let _ := b.target
    exact product_quasi _ _
  arrows := a.arrows.product b.arrows
  extend := a.extend_product b w v
  unique := by
    intro T _ f g h
    apply a.localization.unique_product b.localization
    rw [h]
    exact ⟨forgetBit _ ≫ (i ⊗ₘ j) ≫ g,rfl,rfl⟩

theorem localize_box (a : ExtensionTest W i) (b : ExtensionTest V j)
    (w : Reflexive W) (v : Reflexive V) :
    IsLocalization (boxes W V) (i ⊗ₘ j) := (a.product b w v).localization

end
end WeakUnits.Geometry.Joyal.Marked
