module
public import WeakUnits.LocalPairAttachment
public import WeakUnits.SiteAttachment

@[expose] public section

/-! # Replacing all cells of an attachment by their ordinary presentation pairs -/
namespace WeakUnits.Theta.Site.Attachment
open Theta.Attachment
noncomputable section
variable {C : Cat} {X : SetPre C} {A B : Part X} {I : Type}
    {Y : I → SetPre C} {U : ∀ i, Part (Y i)} (D : Site.Attachment A B Y U)

def localize : Site.Attachment A B (fun i => LocalPair.total (U i))
    (fun i => LocalPair.rim (U i)) where
  atCell i := (LocalPair.evaluate (U i)).seq (D.atCell i)
  old := D.old
  land i t := D.land i (LocalPair.label t)
  boundary i t := D.boundary i (LocalPair.label t)
  cover := by
    intro x s b a
    obtain ⟨i,t,h⟩ := D.cover s b a
    have n : ¬ (U i).has t := fun m => a ((congrArg A.has h).mp ((D.boundary i t).mpr m))
    exact ⟨i,LocalPair.name t n,(congrArg (D.atCell i).app (LocalPair.label_name t n)).trans h⟩
  separate := by
    intro x i j s t m n e
    have u := D.separate i j (LocalPair.label s) (LocalPair.label t) m n e
    obtain rfl : i = j := congrArg Sigma.fst u
    have a : LocalPair.label s = LocalPair.label t := (Sigma.mk.inj u).2 |> eq_of_heq
    rw [LocalPair.separates m a]

def keep (H : I → Prop) (w : ∀ i, ¬ H i → U i = full _) :
    Site.Attachment A B (fun i : Subtype H => Y i.val) (fun i => U i.val) where
  atCell i := D.atCell i.val
  old := D.old
  land i := D.land i.val
  boundary i := D.boundary i.val
  cover := by
    intro x s b a
    obtain ⟨i,t,h⟩ := D.cover s b a
    have k : H i := by
      apply Classical.byContradiction
      intro n
      apply a
      rw [← h,D.boundary,w i n]
      exact trivial
    exact ⟨⟨i,k⟩,t,h⟩
  separate := by
    rintro x ⟨i,v⟩ ⟨j,u⟩ s t m n e
    have a := D.separate i j s t m n e
    cases a
    rfl

end
end WeakUnits.Theta.Site.Attachment
