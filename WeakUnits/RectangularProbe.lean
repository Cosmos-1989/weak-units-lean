module
public import WeakUnits.CompleteRows
public import WeakUnits.SaturatedComparison
public import WeakUnits.EndCoefficients

@[expose] public section

/-! # From a marked universal property to a coherent rectangle comparison -/
namespace WeakUnits.Theta
open Site

open Pasting (Arrow Simp Map simplex)
variable {C : Cat} {X Y Z T : Pre C} {K L M : Simp} {x y : C.Obj} {n m k : Nat}

namespace Positive
open Strings Collapse.Wreath
variable {D : Cat} {W : Wide C} {V : Wide D} {F : Index V W}

variable {P Q R G H : Space W}
open Pasting (KanFibration TrivialFibration KanObject HEquiv Homotopic Homotopy)

namespace Row
open Rect
open Bar (Bifunctor)
open Pasting (SimpIso)
variable {A B G H : Space (inj W)} {Y T : Space (inj V)}

noncomputable section
open Entire (whole asMor)
open Pasting.Degeneracy (inject)
open Pasting.ComponentsOf (image_iff inject_iff bridge_image bridge_inject)
open Disks (globes)
open Outer (CompleteSegal)
open Realization (Presents)
variable {X Y T L : Pre (theta n)} {P Q : Space (site n)}
    {A : Marking (globes n) P} {p : Mor P (restrict (site n) X)} {h : (A.valid X).has p.plain}

def probe (p : Mor P (restrict (site n) X)) (T : Pre (theta n)) :=
  Ran.probe (P := whole X) (axesFull n) (p.pull (rho n)) (whole T)

def fullTest (X T : Pre (theta n)) :=
  (unrestricted X T).to.thenMap (Ran.asDerived (whole X) (whole T))

def positiveTest (P : Space (site n)) (T : Pre (theta n)) :=
  Ran.coherent (rho n) P (restrict (site n) T)

theorem fullTest_equiv (k : CompleteSegal T) (X : Pre (theta n)) :
    HEquiv (fullTest X T) :=
  (HEquiv.of_iso (unrestricted X T)).comp
    (Ran.inclusion _ (Entire.injective k.fibrant.injective) (object_kan k.fibrant.injective))

theorem commute (p : Mor P (restrict (site n) X)) (T : Pre (theta n))
    (r : (X.maps T).obj m) :
    (positiveTest P T).app ((Realization.pre p T).app r) =
      (probe p T).app ((fullTest X T).app r) := by
  apply Ran.by_eval
  intro l q u t
  refine (Ran.eval_strict (rho n) _ q u t).trans ?_
  exact ((Ran.probe_eval (P := whole X) (Q := whole T) (axesFull n) (p.pull (rho n)) ((fullTest X T).app r) q u t).trans
    (Ran.eval_strict (Ran.identical _) ((unrestricted X T).to.app r)
      (q.post (Ran.parameters (axesFull n))) u ((p.val _).app t))).symm

theorem probe_equiv (e : Presents A p h) (k : CompleteSegal T) :
    HEquiv (inject (probe p T)) := by
  apply (inject_iff (f := Realization.pre p T) (g := probe p T) (commute p T)
    (fullTest_equiv k X) (Ran.rect_equiv n P k.fibrant)).mp
  exact Pasting.ComponentsOf.inject_of_closed (T := A.valid T) (fun a => A.components a)
    (Realization.test A p h T) (fun _ => rfl) (e T k)

theorem probe_hits (e : Presents A p h) (k : CompleteSegal T)
    (r : (P.maps (restrict (site n) T)).obj m) (a : (A.valid T).has r) :
    (probe p T).saturation.has ((positiveTest P T).app r) := by
  apply (image_iff (f := Realization.pre p T) (g := probe p T) (commute p T)
    (fullTest_equiv k X) (Ran.rect_equiv n P k.fibrant) r).mpr
  rw [Pasting.ComponentsOf.equivalent_range (f := Realization.pre p T)
    (T := A.valid T) (fun q => A.components q) (Realization.test A p h T) (fun _ => rfl) (e T k)]
  exact a
end

end Row
end Positive
end WeakUnits.Theta
