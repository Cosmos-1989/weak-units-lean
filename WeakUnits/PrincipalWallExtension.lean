module
public import WeakUnits.GlobeAndBoundary

@[expose] public section

/-! # Base change of the relative tensor along the prescribed wall -/
namespace WeakUnits.Theta.Attachment
open Site Ordinary Bar
open Pasting (Simp Map Arrow PartialMap Sub KanObject KanFibration HEquiv SimpIso)
variable {C : Cat} {P : SetPre C} {B D : Part P} {T : Pre C}
  {x y z : C.Obj} {m n k : Nat} {K L : Simp} {U : Sub K}
namespace Stage
open Replacements (principal includePrevious intoPartial)
variable (S : Stage B)

theorem principal_old (z : Replacements.Principal B S.domain x n) :
    (∃ p, ((includePrevious S.old).val x).app (m := n) p = z) ↔ B.has z.val.label := by
  constructor
  · rintro ⟨p,rfl⟩
    exact p.property
  intro h
  exact ⟨⟨_,h⟩,Subtype.ext (RelativeEntry.old_ext rfl h)⟩

theorem ends_mono : SmallObject.Mono S.ends :=
  BoundaryTensor.base_mono _ _

theorem wall_extension :
    SmallObject.Attachment S.ends S.wall.const S.tubeMap (includePrevious S.old) where
  comm := Transform.ext fun _ _ p => Subtype.ext (RelativeEntry.old_ext rfl p.property)
  mono := fun x n p q h =>
    Replacements.previous_mono B S.domain x n (congrArg Subtype.val h)
  cover z := by
    by_cases h : B.has z.val.label
    · exact Or.inl ((S.principal_old z).mpr h)
    exact Or.inr (S.over_active z h)
  boundary := by
    intro x n p s e
    have w : B.has (S.encode p).val.label := (S.principal_old _).mp ⟨s,e.symm⟩
    exact (BoundaryTensor.boundary_iff p).mpr w
  separate p q e h :=
    S.encode_injective e fun v => h ((S.principal_old _).mpr v)

theorem tube_pushout :
    SmallObject.Pushout S.ends S.wall.const S.tubeMap (includePrevious S.old) :=
  S.wall_extension.pushout

end Stage

end WeakUnits.Theta.Attachment
