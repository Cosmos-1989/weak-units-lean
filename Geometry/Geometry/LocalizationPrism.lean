module
public import Geometry.DirectedLocalization
public import Geometry.NerveTransformation
public import WeakUnits.LocalizedInclusions

@[expose] public section

/-! # Directed transformations with endpoints fixed over the ordinary nerve -/

namespace WeakUnits.Geometry.Localization
open CategoryTheory Opposite Categories Bisimplicial MonoidalCategory MonoidalClosed
open scoped Simplicial
noncomputable section
open Ordinary (Relative RelFun)
variable {C D : Relative.{1,0}} {T K : SSet.{1}}
open Rezk.Kan hiding pre post
open Joyal.Prism (atPoint endAt)
variable [(weak C).IsMultiplicative] [(weak D).IsMultiplicative]

theorem quasiUnit_mono (C : Relative.{1,0}) [(weak C).IsMultiplicative] :
    CategoryTheory.Mono (quasiUnit C) := by
  rw [← actual_unit]
  have u : CategoryTheory.Mono (Ho.horizontalMap (MG.localize (identities C))) := by
    rw [NatTrans.mono_iff_mono_app]
    intro k
    exact (CategoryTheory.mono_iff_injective _).mpr
      (MG.mono_localize (identities C) (k.unop.len,()) 0)
  infer_instance

theorem extend_prism [T.Quasicategory] (F G : quasi C ⟶ T)
    (u : Δ[1] ⊗ original C ⟶ T)
    (l : endAt _ 0 ≫ u = quasiUnit C ≫ F) (r : endAt _ 1 ≫ u = quasiUnit C ≫ G) :
    ∃ v : Δ[1] ⊗ quasi C ⟶ T, endAt _ 0 ≫ v = F ∧ endAt _ 1 ≫ v = G ∧
      Δ[1] ◁ quasiUnit C ≫ v = u := by
  let _ := quasiUnit_mono C
  exact (isLocalization C).directed_extension F G u l r

theorem atPoint_precise {X Y Z : SSet.{1}} (f : X ⟶ Y) (v : Δ[1] ⊗ Y ⟶ Z)
    (x : X _⦋0⦌) :
    atPoint v (f.app _ x) = atPoint (Δ[1] ◁ f ≫ v) x :=
  congrArg (v.app _) (Prod.ext rfl (SSet.σ_naturality_apply f 0 x).symm)

theorem extend_transformation (F G : RelFun C D)
    (t : (localizer F).functor ⟶ (localizer G).functor) :
    ∃ v : Δ[1] ⊗ quasi C ⟶ quasi D,
      endAt _ 0 ≫ v = inducedQuasi F ∧ endAt _ 1 ≫ v = inducedQuasi G ∧
      Δ[1] ◁ quasiUnit C ≫ v = cylinderMap t ≫ quasiUnit D := by
  let _ := isQuasi D
  apply extend_prism
  · rw [← Category.assoc,cylinder_start,quasiUnit_natural]
  rw [← Category.assoc,cylinder_end,quasiUnit_natural]

end
end WeakUnits.Geometry.Localization
