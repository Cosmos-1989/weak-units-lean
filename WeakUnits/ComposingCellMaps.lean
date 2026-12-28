module
public import WeakUnits.TowerProduct

@[expose] public section

/-! # Strict composition preserves the recursive unit test on maps -/

namespace WeakUnits.Cells.Native.Tower.Strict
open Theta Theta.Site Theta.Strings Theta.Collapse.Wreath Theta.Positive
open Coord
noncomputable section
variable {B C : Type} {d n w : Nat} {S : Signature B d w} {T : Signature C d w}
    {f : FaceMap S T} {X : Tower w S n} {Y : Tower w T n}

variable {D : Type} {R : Signature D d w} {g : FaceMap T R} {Z : Tower w R n}

theorem head_seq (p : Strict f X Y) (q : Strict g Y Z) :
    head (p.seq q) = (head p).seq (head q) := by
  cases p <;> cases q <;> rfl

theorem preserves_seq {p : Strict f X Y} {q : Strict g Y Z}
    (r : p.preservesCells) (s : q.preservesCells) : (p.seq q).preservesCells := by
  induction p generalizing D with
  | last m =>
    cases q with
    | last => trivial
  | @step B C d n S T f h A L U V m u ih =>
    cases q with
    | step l t =>
      refine ⟨?_,ih r.2 s.2⟩
      change keepsCells h (m.seq l) (u.seq t)
      intro a x v k
      erw [head_seq u t]
      exact s.1 _ _ _ (r.1 a x v k)

end
end WeakUnits.Cells.Native.Tower.Strict
