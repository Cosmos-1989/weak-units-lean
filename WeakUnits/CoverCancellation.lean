module
public import WeakUnits.CoverDetectsUnits
public import WeakUnits.ComposingCellMaps

@[expose] public section

/-! # Cancellation of a cover after a strict map -/

namespace WeakUnits.Cells.Native.Tower.Strict
open Theta Theta.Site Theta.Strings Theta.Collapse.Wreath Theta.Positive
open Labels (FamilyOf atoms down entry ClassOf Correct point cell inner room)
open Outer (CompleteSegal ob)
open Labels.Joint (individual Dense)
open Recognition (Covers)
open Coord
noncomputable section
variable {B C : Type} {d n w : Nat} {S : Signature B d w} {T : Signature C d w}
    {f : FaceMap S T} {X : Tower w S n} {Y : Tower w T n}

variable {D : Type} {R : Signature D d w} {g : FaceMap T R} {Z : Tower w R n}
    {p : Strict f X Y} {q : Strict g Y Z}

theorem FibreCover.cancel_units (v : q.FibreCover) :
    (p.seq q).preservesCells ↔ p.preservesCells := by
  refine ⟨?_,fun r => preserves_seq r v.preserves⟩
  induction p generalizing D with
  | last => intro; trivial
  | @step B C d n S T f h A L U V m u ih =>
    cases q with
    | step l t =>
      intro r
      change keepsCells h (m.seq l) (u.seq t) ∧ (u.seq t).preservesCells at r
      refine ⟨?_,ih v.2 r.2⟩
      intro a x b w
      apply (v.unit _).mpr
      have e := r.1 a x b w
      erw [head_seq u t] at e
      exact e

theorem FibreCover.cancel_dk (v : q.FibreCover) :
    (p.seq q).cellDK ↔ p.cellDK := by
  induction p generalizing D with
  | last m =>
    cases q with
    | last l =>
      constructor
      · intro r a
        constructor
        · intro x y e
          exact (r a).1 (congrArg (l.val _) e)
        intro z
        obtain ⟨x,k⟩ := (r a).2 (l.val _ z)
        exact ⟨x,(v _).1 k⟩
      intro r a
      exact ⟨(v _).1.comp (r a).1,(v _).2.comp (r a).2⟩
  | @step B C d n S T f h A L U V m u ih =>
    cases q with
    | @step _ _ _ _ _ _ _ _ _ M _ W l t =>
      change ((m.seq l).OntoMod (equivalent (Tower.step h M W)) ∧ (u.seq t).cellDK) ↔ _
      rw [cellDK]
      refine and_congr ?_ (ih v.2)
      constructor
      · intro r a y
        obtain ⟨x,k⟩ := r a (l.val _ y)
        exact ⟨x,(v.detects _ _ _).mpr k⟩
      intro r a z
      obtain ⟨y,rfl⟩ := v.1 _ z
      obtain ⟨x,k⟩ := r a y
      exact ⟨x,(v.detects _ _ _).mp k⟩

end
end WeakUnits.Cells.Native.Tower.Strict
