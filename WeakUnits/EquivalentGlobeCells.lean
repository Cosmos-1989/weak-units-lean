module
public import WeakUnits.ParallelBoundary
public import WeakUnits.SplitRepresentables
public import WeakUnits.SaturationEquivalence

@[expose] public section

/-! # Equivalence components on a pure globe, before and after comparison -/
namespace WeakUnits.Theta.Positive.PureSite
open Site Strings Collapse Rect
open Pasting (Arrow Simp Map TrivialFibration KanObject HEquiv)
noncomputable section
variable {n : Nat} {x y z : (theta n).Obj}


namespace Fold
variable (r : Disks.Pair n)
variable {X : Pre (theta n)} {Y : Pre (siteCat n)} {m : Nat}

open Pasting (Over KanFibration)
variable {B : Simp} (p : Map (Y.obj (small r)) B)

open Pasting.Degeneracy (inject)
open Pasting.ComponentsOf (saturated fibration inject_iff complete_iff)

variable (q : Presents X Y)

abbrev invertible := (image r q).saturation

def Complete (X : Pre (theta n)) :=
  Vertical.Anodyne (Pasting.inside (X.act r.down).range (X.act r.down).saturation)

theorem before (k : InjectiveFibrant X) (u : Complete r X) :
    HEquiv (inject (X.act r.down)) := by
  have f : KanFibration (X.act (r.faces.face false)) :=
    Entire.Saturation.fibration r.down (r.faces.face false) X (r.split false) k
  exact (complete_iff (f := X.act r.down) (r := X.act (r.faces.face false))
    (fun a => (X.comp _ _ a).trans
      ((congrArg (fun g => (X.act g).app a) (r.split false)).trans (X.ident a))) f).mp u

theorem saturated_equivalence (k : InjectiveFibrant X) (u : Complete r X) :
    HEquiv (inject (image r q)) :=
  (inject_iff (i := Pasting.identity (X.obj r.low)) (j := q.compare.val (large r))
    (g := image r q) (f := X.act r.down) (fun _ => rfl)
    ⟨Pasting.identity _,.refl _,.refl _⟩
    (q.equivalence ⟨r.high,pure_globe n _ r.isHigh⟩)).mp (before r k u)

abbrev endAt (i) := (invertible r q).incl.thenMap (Y.act (face r i))

theorem end_equivalence (k : InjectiveFibrant X) (u : Complete r X) (i) :
    HEquiv (endAt r q i) := by
  apply HEquiv.cancel_left (saturated_equivalence r q k u)
  have s : (inject (image r q)).thenMap (endAt r q i) = q.compare.val (small r) :=
    Map.ext fun a => image_side r q a i
  rw [s]
  exact q.equivalence ⟨r.low,pure_globe n _ r.isLow⟩

end Fold

end
end WeakUnits.Theta.Positive.PureSite
