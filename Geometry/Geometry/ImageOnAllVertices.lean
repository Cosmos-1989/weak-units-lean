module
public import Geometry.ImageByComparison

@[expose] public section

/-! # The image at an arbitrary vertex of any localization, in terms of the original source -/
namespace WeakUnits.Geometry.Localization
open CategoryTheory Opposite Categories
open scoped Simplicial
open Ordinary (Relative RelFun)
open Joyal.Marked (IsLocalization)
open Joyal.Image (Range Linked)
noncomputable section
variable {C D : Relative.{1,0}} [(weak C).IsMultiplicative] [(weak D).IsMultiplicative]
    {F : RelFun C D} {P : Base D → Prop} {Y : SSet.{1}} {j : original D ⟶ Y}
theorem ImageTest.vertices (h : ImageTest F P) (k : IsLocalization (marked D) j)
    (y : Y _⦋0⦌) :
    RepresentsProperty j P y ↔
      ∃ x : Base C, Linked (X := Y)
        (j.app _ (nerveEquiv.symm ((localizer F).functor.obj x))) y := by
  let _ := k.target
  obtain ⟨p,e⟩ := over_exists F (isLocalization C) k
  have t := (h.transport (isLocalization C) k e).2
  rw [← range_property k t]
  have squares (x : Base C) :
      Linked (X := Y) (p.app _ ((quasiUnit C).app _ (nerveEquiv.symm x)))
        (j.app _ (nerveEquiv.symm ((localizer F).functor.obj x))) := by
    have u := Joyal.Image.link e (nerveEquiv.symm x)
    rw [NatTrans.comp_app,NatTrans.comp_app] at u
    exact (congrArg (j.app (op ⦋0⦌)) (nerveMap_app_mk₀ (localizer F).functor x)) ▸ u
  constructor
  · rintro ⟨z,u⟩
    obtain ⟨x,v⟩ := objects_onto (isLocalization C) z
    exact ⟨x,(squares x).symm.trans ((v.map p).trans u)⟩
  rintro ⟨x,u⟩
  exact ⟨_,(squares x).trans u⟩

end
end WeakUnits.Geometry.Localization
