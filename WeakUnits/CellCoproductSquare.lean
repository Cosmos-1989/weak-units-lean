module
public import WeakUnits.CellCoproductMaps

@[expose] public section

/-! # Simultaneous attachment as a pushout of simplicial presheaves -/
namespace WeakUnits.Theta.Site.Attachment
noncomputable section
variable {C : Cat} {X : SetPre C} {A B : Part X} {I : Type}
    {Y : I → SetPre C} {U : ∀ i, Part (Y i)} (D : Site.Attachment A B Y U)
open Theta.Positive.Assembly

theorem asSquare : SmallObject.Attachment (edge U) D.walls D.fill D.advance.const where
  comm := D.commute
  mono := fun _ _ _ _ h => Subtype.ext (congrArg (fun t => t.val) h)
  cover := by
    intro x m t
    by_cases a : A.has t.val
    · exact .inl ⟨⟨_,a⟩,rfl⟩
    obtain ⟨i,s,u⟩ := D.cover _ t.property a
    exact .inr ⟨⟨i,s⟩,Subtype.ext u⟩
  boundary := by
    rintro x m ⟨i,s⟩ z u
    have v : (D.atCell i).app s = z.val := congrArg (fun t => t.val) u
    exact ⟨⟨i,⟨s,(D.boundary i s).mp ((congrArg A.has v).mpr z.property)⟩⟩,rfl⟩
  separate := by
    rintro x m ⟨i,s⟩ ⟨j,t⟩ u h
    have e : (D.atCell i).app s = (D.atCell j).app t := congrArg (fun t => t.val) u
    have v : ¬ A.has ((D.atCell i).app s) := fun k => h ⟨⟨_,k⟩,rfl⟩
    exact D.separate i j s t (fun k => v ((D.boundary i s).mpr k))
      (fun k => v ((congrArg A.has e).mpr ((D.boundary j t).mpr k))) e

theorem coproduct_square :
    SmallObject.Pushout (edge U) D.walls D.fill D.advance.const :=
  D.asSquare.pushout

end
end WeakUnits.Theta.Site.Attachment
