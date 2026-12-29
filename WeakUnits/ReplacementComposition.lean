module
public import WeakUnits.ReplacementArrows

@[expose] public section

/-! # The simplicial category of strictly commuting lifts over globular maps -/
namespace WeakUnits.Cells.Native.Globular
open Theta Theta.Site Theta.Strings Theta.Collapse.Wreath Theta.Positive
open Outer (CompleteSegal)
open Realization (Pointwise insert realize)
open Pasting (HEquiv Simp Map TrivialFibration simplex discrete)
open Rect.Multi (truncated)
noncomputable section
variable {n m k : Nat} {A B D : Model n}

namespace Replacement
open Parameters (Maps const compose)
open Pasting.Fork (first last)
variable {X : Replacement A} {Y : Replacement B} {Z : Replacement D}

theorem left (u : (hom X Y).obj m) : mul (one X m) u = u :=
  Pasting.Fork.Pair.ext ((source n).left u.fst) rfl

theorem right (u : (hom X Y).obj m) : mul u (one Y m) = u :=
  Pasting.Fork.Pair.ext ((source n).right u.fst) rfl

theorem assoc {F : Model n} {L : Replacement F} (u : (hom X Y).obj m)
    (v : (hom Y Z).obj m) (w : (hom Z L).obj m) :
    mul (mul u v) w = mul u (mul v w) :=
  Pasting.Fork.Pair.ext ((source n).assoc u.fst v.fst w.fst) rfl

theorem reindex (p : Pasting.Arrow k m) (u : (hom X Y).obj m) (v : (hom Y Z).obj m) :
    (hom X Z).act p (mul u v) = mul ((hom X Y).act p u) ((hom Y Z).act p v) :=
  Pasting.Fork.Pair.ext rfl rfl

def composition (X : Replacement A) (Y : Replacement B) (Z : Replacement D) :
    Pasting.Map (Theta.times (hom X Y) (hom Y Z)) (hom X Z) :=
  ⟨fun t => mul t.1 t.2,fun p t => (reindex p t.1 t.2).symm⟩

theorem compatible (u : (hom X Y).obj m) (v : (hom Y Z).obj m) :
    (square X Z).app (mul u v) =
      Comparisons.join ((square X Y).app u) ((square Y Z).app v) :=
  Pasting.Fork.Pair.ext
    (congrArg (const (simplex m)) (Arrow.compose u.fst v.fst)) rfl

theorem point (u : (hom X Y).obj m) (t : (simplex m).obj 0) :
    (Arrow.send u.fst).thenMap Y.inc =
      X.inc.thenMap (Parameters.atVertex t u.snd) :=
  congrArg (Parameters.atVertex t) u.meet

private theorem two_squares {P Q : Positive.Space (site n)}
    {U V E F : Pre (theta n)} {a : Mor P Q}
    {i : Mor P (restrict (site n) U)} {j : Mor Q (restrict (site n) V)}
    {r : Transform U E} {s : Transform V F} {f : Transform U V} {g : Transform E F}
    (e : i.seq (arrow (site n) f) = a.seq j) (d : f.thenMap s = r.thenMap g) :
    (i.seq (arrow (site n) r)).seq (arrow (site n) g) =
      a.seq (j.seq (arrow (site n) s)) :=
  (congrArg (fun q => i.seq (arrow (site n) q)) d.symm).trans
    (congrArg (fun z => Mor.seq z (arrow (site n) s)) e)

theorem label_at (u : (hom X Y).obj m) (t : (simplex m).obj 0) :
    X.label.seq (arrow (site n) (Parameters.atVertex t u.snd)) =
      ((Arrow.read u.fst).onNerve.mor .unit).seq Y.label :=
  two_squares (r := X.inc) (s := Y.inc) (Arrow.natural u.fst) (point u t)

end Replacement
end
end WeakUnits.Cells.Native.Globular
