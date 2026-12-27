module
public import WeakUnits.FiniteTowerMaps

@[expose] public section

/-! # Associativity and functoriality at every height -/
namespace WeakUnits.Cells
open Theta Theta.Site Theta.Strings Theta.Collapse.Wreath Theta.Positive
noncomputable section

namespace Native
variable {B C D : Type} {n d w : Nat} {S : Signature B d w} {T : Signature C d w}
    {R : Signature D d w} {f : FaceMap S T}
namespace Tower.Strict
variable {U : Tower w S n} {V : Tower w T n} {L : Tower w R n} {g : FaceMap T R}

theorem left (p : Strict f U V) : (ident U).seq p = p := by
  induction p with
  | last => rfl
  | step a t ih => exact congrArg (step a) ih

theorem right (p : Strict f U V) : p.seq (ident V) = p := by
  induction p with
  | last => rfl
  | step a t ih => exact congrArg (step a) ih

theorem assoc {E : Type} {K : Signature E d w} {M : Tower w K n} {r : FaceMap R K}
    (p : Strict f U V) (q : Strict g V L) (s : Strict r L M) :
    (p.seq q).seq s = p.seq (q.seq s) := by
  induction p generalizing D E with
  | last => cases q; cases s; rfl
  | step a _ ih =>
    cases q with
    | step b v =>
      cases s with
      | step c t => exact congrArg (step ((a.seq b).seq c)) (ih v t)

theorem app_id (Q : Tower w S n) (X : (theta n).Obj) (a : B) (t : (Q.system.atShape X).X a) :
    ((ident Q).onNerve.atShape X).val a t = t := by
  induction Q with
  | last => rfl
  | step h A Q ih =>
    refine String.ext (fun _ _ => rfl) ?_
    exact fun j => heq_of_eq (ih _ _ (t.cell j))

theorem app_seq (p : Strict f U V) (q : Strict g V L)
    (X : (theta n).Obj) (a : B) (t : (U.system.atShape X).X a) :
    ((p.seq q).onNerve.atShape X).val a t =
      (q.onNerve.atShape X).val _ ((p.onNerve.atShape X).val a t) := by
  induction p generalizing D with
  | last => cases q; rfl
  | step u _ ih =>
    cases q with
    | step v r =>
      refine String.ext (fun _ _ => rfl) ?_
      exact fun j => heq_of_eq (ih r _ _ (t.cell j))

end Tower.Strict
end Native
end
end WeakUnits.Cells
