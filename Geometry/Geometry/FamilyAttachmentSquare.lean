module
public import Geometry.MonicCobaseSquare
public import Geometry.PresheafFamilyCones
public import WeakUnits.CellCoproductSquare

@[expose] public section

/-! # Each simultaneous attachment is an ordinary and a derived coproduct pushout -/
namespace WeakUnits.Geometry.Sites.FamilyAttachment
open CategoryTheory Limits
noncomputable section
open Theta Theta.Site Site.Attachment
open MarkedCompletion.Explicit
variable {C : Theta.Cat} {X : SetPre C} {A B : Part X} {I : Type}
    {Y : I → SetPre C} {U : ∀ i, Part (Y i)} (D : Site.Attachment A B Y U)

def coproduct (U : ∀ i, Part (Y i)) :
    ∐ terms (Site.Attachment.rims U) ⟶ ∐ terms (Site.Attachment.spaces Y) :=
  Limits.Sigma.map (fun i => transform (U i).embed.const)

theorem arrow_eq (U : ∀ i, Part (Y i)) :
    transform (edge U) ≫ (sumIso (Site.Attachment.spaces Y)).hom =
      (sumIso (Site.Attachment.rims U)).hom ≫ coproduct U := by
  apply sum_ext
  intro i
  have e : inject (Site.Attachment.rims U) i ≫ transform (edge U) =
      transform (U i).embed.const ≫ inject (Site.Attachment.spaces Y) i := rfl
  rw [← Category.assoc,e,Category.assoc,sum_injection,← Category.assoc,sum_injection]
  exact (Sigma.ι_map (fun i => transform (U i).embed.const) i).symm

theorem ordinary : IsPushout (transform (edge U)) (transform D.walls)
    (transform D.fill) (transform D.advance.const) :=
  pushout_of_read D.coproduct_square

theorem monic (U : ∀ i, Part (Y i)) : Mono (transform (edge U)) :=
  (mono_iff _).mpr (Site.Attachment.mono (U := U))

theorem derived : Cobase.Derived (transform (edge U)) (transform D.walls)
    (transform D.fill) (transform D.advance.const) :=
  Cobase.derived_of_mono (ordinary D) (monic U)

end
end WeakUnits.Geometry.Sites.FamilyAttachment
