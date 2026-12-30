module
public import WeakUnits.StringAssembly

@[expose] public section

/-! # The old presheaf with the homotopy colimit of representables glued along the proper parts -/
namespace WeakUnits.Theta.Attachment
open Site Ordinary Bar
open Pasting (Simp Map Arrow PartialMap Sub KanObject KanFibration HEquiv SimpIso)
variable {C : Cat} {P : SetPre C} {B D : Part P} {T : Pre C}
  {x y z : C.Obj} {m n k : Nat} {K L : Simp} {U : Sub K}
namespace Replacements

def recover (s : RelativeEntry B D x n) (h : ¬ B.has s.label) : Frame D x n :=
  ⟨(s.trace h).post (presentations D s.label).forget,(s.trace h).first.2.val⟩

theorem entry_recover (s : RelativeEntry B D x n) (h : ¬ B.has s.label) :
    (recover s h).entry B = s :=
  RelativeEntry.ext (s.trace h).first.2.property (fun _ _ => rfl)
    (fun l _ => heq_of_eq (Frame.leg_entry B _ l))

theorem recover_entry (p : Frame D x n) (h : ¬ B.has p.label) :
    recover (p.entry B) h = p := Frame.ext rfl (heq_of_eq (p.leg_entry B h))

theorem old_iff (s : RelativeEntry B D x n) :
    (∃ u, ((previous B D).val x).app (m := n) u = s) ↔ B.has s.label := by
  constructor
  · rintro ⟨u,rfl⟩
    exact u.property
  exact fun h => ⟨⟨_,h⟩,RelativeEntry.old_ext rfl h⟩

theorem attachment (B D : Part P) :
    SmallObject.Attachment (includeBar B D) (attachBar B D) (assemble B D) (previous B D) where
  comm := Transform.ext fun _ _ s => RelativeEntry.old_ext rfl s.property
  mono := previous_mono B D
  cover s := by
    by_cases h : B.has s.label
    · exact Or.inl ((old_iff s).mpr h)
    exact Or.inr ⟨_,entry_recover s h⟩
  boundary p s e :=
    ⟨⟨p,(congrArg B.has (congrArg RelativeEntry.label e)).mpr s.property⟩,rfl⟩
  separate := by
    intro x n p u e k
    have h : ¬ B.has (p.entry B).label := fun a => k ((old_iff _).mpr a)
    change p.entry B = u.entry B at e
    have v : ¬ B.has (u.entry B).label := e ▸ h
    have w : ∀ (s t : RelativeEntry B D x n) (l : ¬ B.has s.label) (r : ¬ B.has t.label),
        s = t → recover s l = recover t r := by
      rintro s _ l r rfl
      rfl
    exact (recover_entry p h).symm.trans ((w _ _ h v e).trans (recover_entry u v))

theorem pushout (B D : Part P) :
    SmallObject.Pushout (includeBar B D) (attachBar B D) (assemble B D) (previous B D) :=
  (attachment B D).pushout

end Replacements

end WeakUnits.Theta.Attachment
