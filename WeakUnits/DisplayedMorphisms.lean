module
public import WeakUnits.DisplayedRealization
public import WeakUnits.HomotopyChange

@[expose] public section

/-! # Functoriality on the original unitalizations with no coherent choices assumed -/
namespace WeakUnits.Cells.Native.Globular
open Theta Theta.Site Theta.Strings Theta.Collapse.Wreath Theta.Positive
open Outer (CompleteSegal)
open Realization (Pointwise insert realize)
open Pasting (HEquiv Simp Map TrivialFibration simplex discrete)
open Rect.Multi (truncated)
noncomputable section
variable {n m k : Nat} {A B D : Model n}

namespace Display
variable (P : Display A) (Q : Display B) (R : Display D)

open Theta.Positive (Related)

private theorem relative_cancel {C : Theta.Cat} {A B T : Pre C}
    (p : Transform A B) (k : InjectiveFibrant T) (w : Theory.Pointwise p)
    {u v : Transform B T} (e : Related (p.thenMap u) (p.thenMap v)) : Related u v :=
  (Entire.into_equiv w k).one e

private theorem deformation {C : Theta.Cat} {A B : Pre C}
    (i : Transform A B) (p : Transform B A) (k : InjectiveFibrant B)
    (w : Theory.Pointwise i) (h : i.thenMap p = Transform.id _) :
    Related (p.thenMap i) (Transform.id _) := by
  apply relative_cancel i k w
  change Related ((i.thenMap p).thenMap i) i
  rw [h]
  rfl

private theorem paste {C : Theta.Cat} {A B D U V W : Pre C}
    {i : Transform A U} {j : Transform B V} {k : Transform D W}
    {f : Transform A B} {g : Transform B D} {u : Transform U V} {v : Transform V W}
    (a : Related (i.thenMap u) (f.thenMap j))
    (b : Related (j.thenMap v) (g.thenMap k)) :
    Related (i.thenMap (u.thenMap v)) ((f.thenMap g).thenMap k) :=
  (a.post v).trans (b.pre f)

def Represents (f : Arrow A B) (u : Transform P.obj Q.obj) : Prop :=
  Related (P.compare.thenMap u) (f.send.thenMap Q.compare)

theorem unique {f : Arrow A B} {u v : Transform P.obj Q.obj}
    (a : P.Represents Q f u) (b : P.Represents Q f v) : Related u v :=
  relative_cancel P.compare Q.complete.fibrant.injective P.weak (Related.trans a (Related.symm b))

theorem identity : P.Represents P (Arrow.id A) (Transform.id _) := by
  unfold Represents
  rw [Arrow.identity]
  rfl

theorem compose {f : Arrow A B} {g : Arrow B D}
    {u : Transform P.obj Q.obj} {v : Transform Q.obj R.obj}
    (a : P.Represents Q f u) (b : Q.Represents R g v) :
    P.Represents R (f.seq g) (u.thenMap v) := by
  unfold Represents
  rw [Arrow.compose]
  exact paste (i := P.compare) (j := Q.compare) (k := R.compare) (f := f.send) (g := g.send) a b

theorem detects {f : Arrow A B} {u : Transform P.obj Q.obj} (e : P.Represents Q f u) :
    Pointwise u ↔ f.read.DK := by
  rw [← f.criterion]
  constructor
  · intro w t
    exact HEquiv.cancel_right (Q.weak t)
      (HEquiv.transport (Row.at_entry (a := P.compare.thenMap u)
        (b := f.send.thenMap Q.compare) e t) ((P.weak t).comp (w t)))
  intro w t
  exact HEquiv.cancel_left (P.weak t)
    (HEquiv.transport (Row.at_entry (a := P.compare.thenMap u)
      (b := f.send.thenMap Q.compare) e t).symm ((w t).comp (Q.weak t)))

theorem retract_homotopy :
    Related (P.back.thenMap P.cap) (Transform.id _) :=
  deformation P.cap P.back P.replacement.complete.fibrant.injective P.cylinder.weak_cap P.split

end Display
end
end WeakUnits.Cells.Native.Globular
