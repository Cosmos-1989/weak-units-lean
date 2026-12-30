module
public import Geometry.ProperStringCofibration
public import WeakUnits.TermPresentations

@[expose] public section

/-! # The actual pure globe, the presentation category and its attaching square -/
namespace WeakUnits.Geometry.Sites.Principal
open CategoryTheory Limits
open Theta Theta.Site Theta.Positive Theta.Positive.PureSite Theta.Attachment
open Theta.Positive.PureSite.Term
noncomputable section
variable {n : ℕ} {P : SetPre (siteCat n)} {p : Cell P} (A : Step p)

theorem actual_boundary : A.stage.sphere = (bound n).sk (peak n) := A.boundary

theorem unique_open {x : (siteCat n).Obj} (f : (siteCat n).hom x (peak n)) :
    ¬ A.stage.sphere.has f ↔ x = peak n ∧ HEq f ((siteCat n).unit x) := by
  refine ⟨fun h => only_top f (Step.high (s := A.larger.res f A.topCell) h),?_⟩
  rintro ⟨rfl,h⟩
  obtain rfl := eq_of_heq h
  change ¬ A.smaller.has (A.larger.res ((siteCat n).unit _) A.topCell)
  rw [A.larger.ident]
  exact A.new_top

theorem nerve :
    Bar.seq A.encode A.decode = Bar.ident (presentations p) ∧
      Bar.seq A.decode A.encode = Bar.ident A.stage.punctured :=
  ⟨A.encode_decode,A.decode_encode⟩

theorem pure_square :
    (Mono (transform A.stage.inclusion) ∧
      SegalSpace.equivalences (system n) (transform A.stage.inclusion)) ∧
    Cobase.Derived (transform A.stage.upper) (transform A.stage.forget)
      (transform (augmentation A.stage)) (transform (Theta.Site.yoneda A.larger A.topCell).const) ∧
    transform A.stage.ends ≫ transform A.stage.upper =
      transform A.stage.wall.const ≫ transform A.stage.inclusion ∧
    transform A.stage.inclusion ≫ transform (augmentation A.stage) =
      transform A.smaller.embed.const :=
  ⟨(trivial _ A.proper).2,homotopy_pushout _,relative _⟩

end
end WeakUnits.Geometry.Sites.Principal
