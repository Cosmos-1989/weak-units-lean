module
public import WeakUnits.PrincipalSubpresheaf

@[expose] public section

/-! # Replacing the fibres over the principal part by points relative to the old labels -/
namespace WeakUnits.Theta.Attachment
open Site Ordinary Bar
open Pasting (Simp Map Arrow PartialMap Sub KanObject KanFibration HEquiv SimpIso)
variable {C : Cat} {P : SetPre C} {B D : Part P} {T : Pre C}
  {x y z : C.Obj} {m n k : Nat} {K L : Simp} {U : Sub K}
namespace Replacements

def outside (s : Entry D x n) (h : ¬ D.has s.label) (B : Part P) : RelativeEntry B D x n :=
  ⟨s.label,fun _ => s.trace h⟩

theorem outside_simplify (w : Below B D) (s : RelativeEntry B D x n)
    (h : ¬ D.has s.label) :
    outside (((simplify w).val x).app s) h B = s :=
  RelativeEntry.same rfl fun _ _ => HEq.rfl

theorem simplify_outside (w : Below B D) (s : Entry D x n) (h : ¬ D.has s.label) :
    ((simplify w).val x).app (outside s h B) = s :=
  Entry.same rfl fun _ _ => HEq.rfl

theorem discrete_iff (s : Entry D x n) :
    (∃ u, ((constantPart D).val x).app (m := n) u = s) ↔ D.has s.label := by
  constructor
  · rintro ⟨u,rfl⟩
    exact u.property
  exact fun h => ⟨⟨_,h⟩,Entry.old_ext rfl h⟩

theorem principal_attachment (w : Below B D) :
    SmallObject.Attachment (intoPartial B D) (collapse B D) (simplify w) (constantPart D) where
  comm := fixed_principal w
  mono := Attachment.previous_mono (fun _ => id)
  cover s := by
    by_cases h : D.has s.label
    · exact Or.inl ((discrete_iff s).mpr h)
    exact Or.inr ⟨_,simplify_outside w s h⟩
  boundary p s e := ⟨⟨p,(congrArg D.has (congrArg Entry.label e)).mpr s.property⟩,rfl⟩
  separate := by
    intro x n p u e k
    have h : ¬ D.has p.label := fun a => k ((discrete_iff _).mpr a)
    have v : ¬ D.has u.label := (show p.label = u.label from congrArg Entry.label e) ▸ h
    have r : ∀ (s t : Entry D x n) (i : ¬ D.has s.label) (j : ¬ D.has t.label),
        s = t → outside s i B = outside t j B := by
      rintro s _ i j rfl
      rfl
    exact (outside_simplify w p h).symm.trans ((r _ _ h v e).trans (outside_simplify w u v))

theorem principal_pushout (w : Below B D) :
    SmallObject.Pushout (intoPartial B D) (collapse B D) (simplify w) (constantPart D) :=
  (principal_attachment w).pushout

end Replacements

end WeakUnits.Theta.Attachment
