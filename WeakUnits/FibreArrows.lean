module
public import WeakUnits.ShiftedRealization
public import WeakUnits.StrictSourceProducts

@[expose] public section

/-! # Parametrized strict maps into an individual hom model -/
namespace WeakUnits.Cells.Native.Shift
open Theta Theta.Site Theta.Strings Theta.Collapse.Wreath Theta.Positive
open Cells.Native.Globular (Model Arrow)
noncomputable section
variable {C : Type} {n e v : Nat} {T : Signature C e v} {V : Tower v T n}
    {r : V.Recursive} {b : e+n ≤ v} {a : C} {X Y : Model n}
abbrev includeAt (r : V.Recursive) (b : e+n ≤ v) (a : C) :=
  into (atWall a b) (Nat.le_of_eq (Nat.zero_add n)) PUnit.unit r

abbrev restrictAt (r : V.Recursive) (b : e+n ≤ v) (a : C) :=
  back (atWall a b) (Nat.le_of_eq (Nat.zero_add n)) PUnit.unit r

abbrev Label (X : Model n) (V : Tower v T n) (a : C) :=
  Marking.Hom (Decoding.weakUnits X) (V.marks a)

def view (u : Arrow X (model V r b a)) : Label X V a :=
  (Decoding.marked u).seq (includeAt r b a)

def lift (r : V.Recursive) (b : e+n ≤ v) (k : Label X V a) : Arrow X (model V r b a) :=
  Decoding.lift (X := X) (Y := model V r b a) (k.seq (restrictAt r b a))

theorem view_lift (r : V.Recursive) (b : e+n ≤ v) (k : Label X V a) :
    view (lift r b k) = k := by
  unfold view lift
  erw [Decoding.marked_lift]
  apply Marking.Hom.ext
  exact Mor.ext fun _ _ _ => (fibreIso V b a).right _ _ _

theorem lift_view (u : Arrow X (model V r b a)) : lift r b (view u) = u := by
  have eq : (view u).seq (restrictAt r b a) = Decoding.marked u := by
    apply Marking.Hom.ext
    exact Mor.ext fun _ _ _ => (fibreIso V b a).left _ _ _
  unfold lift
  erw [eq]
  exact Decoding.lift_marked u

theorem view_inj {u z : Arrow X (model V r b a)} (e : view u = view z) : u = z :=
  (lift_view u).symm.trans ((congrArg (lift r b) e).trans (lift_view z))

theorem view_seq (p : Arrow Y X) (u : Arrow X (model V r b a)) :
    view (p.seq u) = (Decoding.marked p).seq (view u) := by
  apply Marking.Hom.ext
  apply Mor.ext
  intro t m s
  change (fibreIso V b a).to t PUnit.unit (((p.seq u).read.onNerve.atShape t).val _ s) = _
  rw [Globular.Arrow.read_seq]
  exact congrArg ((fibreIso V b a).to t PUnit.unit) (Tower.Strict.app_seq p.read u.read t _ s)

end
end WeakUnits.Cells.Native.Shift
