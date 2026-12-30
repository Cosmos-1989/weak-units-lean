module
public import WeakUnits.ProperPresentationStrings

@[expose] public section

/-! # Identifying a simplex in a summand with its relative factorization string -/
namespace WeakUnits.Theta.Attachment
open Site Ordinary Bar
open Pasting (Simp Map Arrow PartialMap Sub KanObject KanFibration HEquiv SimpIso)
variable {C : Cat} {P : SetPre C} {B D : Part P} {T : Pre C}
  {x y z : C.Obj} {m n k : Nat} {K L : Simp} {U : Sub K}
namespace Replacements

namespace Frame
variable (B)

def entry (p : Frame D x n) : RelativeEntry B D x n :=
  ⟨p.label,fun _ => (presentations D p.label).lift p.path ⟨p.leg,rfl⟩⟩

theorem leg_entry (p : Frame D x n) (h) : ((p.entry B).trace h).first.2.val = p.leg :=
  congrArg Subtype.val ((presentations D p.label).first p.path ⟨p.leg,rfl⟩)

theorem entry_change (u : Arrow m n) (p : Frame D x n) :
    (p.change u).entry B = (p.entry B).change u := by
  refine RelativeEntry.ext (p.label_change u) (fun _ _ => rfl) ?_
  intro h _
  exact heq_of_eq (leg_entry B _ h)

theorem entry_pull (f : C.hom x y) (p : Frame D y n) :
    (p.pull f).entry B = (p.entry B).pull f := by
  refine RelativeEntry.ext (p.label_pull f) (fun _ _ => rfl) ?_
  intro h k
  exact heq_of_eq ((leg_entry B _ h).trans
    (congrArg (C.mul f) (leg_entry B p (old_before f k))).symm)

end Frame

def assemble (B D : Part P) : Transform (fullBar D) (partialResolution B D) :=
  ⟨fun _ => ⟨Frame.entry B,Frame.entry_change B⟩,Frame.entry_pull B⟩

def previous (B D : Part P) : Transform B.asPre.const (partialResolution B D) where
  val _ := ⟨fun s => ⟨s.val,fun h => (h s.property).elim⟩,fun _ s =>
    RelativeEntry.old_ext rfl s.property⟩
  natural f s := RelativeEntry.old_ext rfl (B.stable f s.property)

theorem previous_mono (B D : Part P) : SmallObject.Mono (previous B D) :=
  fun _ _ _ _ e => Subtype.ext (congrArg RelativeEntry.label e)

end Replacements

end WeakUnits.Theta.Attachment
