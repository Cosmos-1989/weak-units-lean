module
public import Geometry.FullTargetComparison
public import Geometry.RelativeUnits
public import Geometry.LocalizationPrism
public import Geometry.EquivalentSquares

@[expose] public section

/-! # Weak natural changes of relative functors give equivalences of localized functors -/

namespace WeakUnits.Geometry.Localization.Changes
open CategoryTheory Opposite Categories Bisimplicial MonoidalCategory
open scoped Simplicial
open SimplicialHo (Related)
open Joyal.Prism (atPoint endAt Good)
open Ordinary (Relative RelFun Zigzag)
noncomputable section
variable {C D E : Relative.{1,0}} {F G : RelFun C D}

def nat (a : Ordinary.Change F G) : (localizer F).functor ⟶ (localizer G).functor where
  app x := a.val x.val
  naturality _ _ f := a.natural f

section
variable {M : Type*} [Category* M] (L : Base D ⥤ M) [L.IsLocalization (weak D)]

theorem ordinary (h : Zigzag F G) :
    Nonempty ((localizer F).functor ⋙ L ≅ (localizer G).functor ⋙ L) := by
  induction h with
  | step e =>
    let t := Functor.whiskerRight (nat e) L
    have k (x : Base C) : IsIso (t.app x) :=
      CategoryTheory.Localization.inverts L (weak D) (e.val x.val) (e.weak x.val)
    let _ : IsIso t := NatIso.isIso_of_isIso_app _
    exact ⟨asIso t⟩
  | refl => exact ⟨Iso.refl _⟩
  | rev _ r => exact ⟨r.some.symm⟩
  | join _ _ r s => exact ⟨r.some ≪≫ s.some⟩
end

variable [(weak C).IsMultiplicative] [(weak D).IsMultiplicative]

theorem prism (a : Ordinary.Change F G) :
    ∃ v : Δ[1] ⊗ quasi C ⟶ quasi D, endAt _ 0 ≫ v = inducedQuasi F ∧
      endAt _ 1 ≫ v = inducedQuasi G ∧
      Δ[1] ◁ quasiUnit C ≫ v = cylinderMap (nat a) ≫ quasiUnit D ∧ Good v := by
  obtain ⟨v,l,r,b⟩ := extend_transformation F G (nat a)
  refine ⟨v,l,r,b,?_⟩
  let _ := isQuasi D
  apply (Joyal.Image.onto_test (Joyal.Image.localization_onto (extension_test C)) v).mp
  rw [b]
  intro x
  obtain ⟨x,rfl⟩ := CategoryTheory.nerveEquiv.symm.surjective x
  rw [show atPoint (cylinderMap (nat a) ≫ quasiUnit D) (CategoryTheory.nerveEquiv.symm x) =
      (quasiUnit D).app (op ⦋1⦌) (ComposableArrows.mk₁ ((nat a).app x)) from
    congrArg ((quasiUnit D).app (op ⦋1⦌)) (cylinder_arrow (nat a) x)]
  exact (isLocalization D).arrows _ (a.weak x.val)

theorem related (h : Zigzag F G) : Related (inducedQuasi F) (inducedQuasi G) := by
  let _ := isQuasi D
  induction h with
  | step a =>
    obtain ⟨v,l,r,_,g⟩ := prism a
    rw [← l,← r]
    exact Joyal.Inv.related v g
  | refl => exact .refl _
  | rev _ k => exact k.symm
  | join _ _ p q => exact p.trans q

end
end WeakUnits.Geometry.Localization.Changes
