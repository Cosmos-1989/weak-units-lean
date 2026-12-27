module
public import WeakUnits.FiniteTowerMarks

@[expose] public section

/-! # Realization and the natural label on strict maps preserving the marks -/
namespace WeakUnits.Cells
open Theta Theta.Site Theta.Strings Theta.Collapse.Wreath Theta.Positive
noncomputable section

namespace Native
variable {B C D : Type} {n d w : Nat} {S : Signature B d w} {T : Signature C d w}
    {R : Signature D d w} {f : FaceMap S T}
namespace Tower.Strict
variable {U : Tower w S n} {V : Tower w T n} {L : Tower w R n} {g : FaceMap T R}

def Marked (p : Strict f U V) : Prop := Labels.Preserves p.onNerve U.marks V.marks

variable {p : Strict f U V} {q : Strict g V L}

namespace Marked
open Realization

theorem id (U : Tower w S n) : Marked (ident U) := by
  intro a i t e
  exact (congrArg ((U.marks a).has i) (app_id U _ a t).symm).mp e

theorem comp (e : Marked p) (k : Marked q) : Marked (p.seq q) := by
  intro a i t v
  exact (congrArg ((L.marks _).has i) (app_seq p q _ a t).symm).mp (k _ _ _ (e _ _ _ v))

def action (e : Marked p) (a : B) : Transform (U.real a) (V.real (f.map a)) :=
  send (Labels.arrowAt e a)

theorem natural (e : Marked p) (a : B) :
    (U.label a).seq (arrow (site n) (action e a)) =
    (p.onNerve.mor a).seq (V.label (f.map a)) :=
  Realization.natural (Labels.arrowAt e a)

theorem action_id (U : Tower w S n) (a : B) :
    action (id U) a = Transform.id (U.real a) :=
  (congrArg send (show Labels.arrowAt (id U) a = Marking.Hom.unit (U.marks a) from
    Marking.Hom.ext (Mor.ext fun _ _ t => app_id U _ a t))).trans (send_unit _)

theorem action_comp (e : Marked p) (k : Marked q) (a : B) :
    action (comp e k) a = (action e a).thenMap (action k (f.map a)) :=
  (congrArg send (show Labels.arrowAt (comp e k) a =
      (Labels.arrowAt e a).seq (Labels.arrowAt k (f.map a)) from
    Marking.Hom.ext (Mor.ext fun _ _ t => app_seq p q _ a t))).trans (send_comp _ _)

end Marked
end Tower.Strict
end Native
end
end WeakUnits.Cells
