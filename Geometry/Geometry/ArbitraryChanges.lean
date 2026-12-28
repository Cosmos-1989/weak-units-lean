module
public import Geometry.QuasiChanges
public import Geometry.IndependentTheorems

@[expose] public section

/-! # Natural weak equivalences descend to any choices of the two localizations -/

namespace WeakUnits.Geometry.Localization.Changes
open CategoryTheory Opposite Categories Bisimplicial MonoidalCategory
open scoped Simplicial
open SimplicialHo (Related)
open Joyal.Prism (atPoint endAt Good)
open Ordinary (Relative RelFun Zigzag)
noncomputable section
variable {C D E : Relative.{1,0}} {F G : RelFun C D}
open Joyal.Marked (IsLocalization)
variable {X Y Z : SSet.{1}}
  {i : original C ⟶ X} {j : original D ⟶ Y} {k : original E ⟶ Z}

section
variable {M N : Type*} [Category* M] [Category* N]
  (L : Base C ⥤ M) (R : Base D ⥤ N) [L.IsLocalization (weak C)] [R.IsLocalization (weak D)]

theorem liftIso (z : Zigzag F G) (p q : M ⥤ N)
    (l : (localizer F).functor ⋙ R ≅ L ⋙ p) (r : (localizer G).functor ⋙ R ≅ L ⋙ q) :
    Nonempty (p ≅ q) := by
  let _ : CategoryTheory.Localization.Lifting L (weak C) ((localizer F).functor ⋙ R) p :=
    ⟨l.symm⟩
  let _ : CategoryTheory.Localization.Lifting L (weak C) ((localizer G).functor ⋙ R) q :=
    ⟨r.symm⟩
  exact ⟨CategoryTheory.Localization.liftNatIso L (weak C) _ _ p q (ordinary R z).some⟩
end

theorem under (b : IsLocalization (marked D) j) (z : Zigzag F G) :
    Related (originalMap F ≫ j) (originalMap G ≫ j) := by
  let _ := b.target
  induction z with
  | step a =>
    let u := cylinderMap (nat a) ≫ j
    have h : Good u := by
      intro x
      obtain ⟨x,rfl⟩ := CategoryTheory.nerveEquiv.symm.surjective x
      rw [show atPoint u (CategoryTheory.nerveEquiv.symm x) =
          j.app (op ⦋1⦌) (ComposableArrows.mk₁ ((nat a).app x)) from
        congrArg (j.app (op ⦋1⦌)) (cylinder_arrow (nat a) x)]
      exact b.arrows _ (a.weak x.val)
    have e := Joyal.Inv.related u h
    unfold u at e
    rw [← Category.assoc,cylinder_start,← Category.assoc,cylinder_end] at e
    exact e
  | refl => exact .refl _
  | rev _ h => exact h.symm
  | join _ _ h v => exact h.trans v

theorem over (z : Zigzag F G) (a : IsLocalization (marked C) i)
    (b : IsLocalization (marked D) j) {p q : X ⟶ Y}
    (l : OverFunctor F i j p) (r : OverFunctor G i j q) : Related p q := by
  let _ := b.target
  exact a.uniqueness (Related.trans l ((under b z).trans (Related.symm r)))

end
end WeakUnits.Geometry.Localization.Changes
