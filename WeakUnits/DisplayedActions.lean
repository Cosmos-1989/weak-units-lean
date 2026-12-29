module
public import WeakUnits.DisplayedMorphisms

@[expose] public section

/-! # The induced morphisms of the recursive targets are independent on components -/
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
open Replacement (hom over)

abbrev lifts (f : Arrow A B) := over P.replacement Q.replacement f

theorem contractible (f : Arrow A B) : Pasting.Fillers.Acyclic (P.lifts Q f) :=
  Replacement.choices _ _ _

def evaluate {f : Arrow A B} (x : (P.lifts Q f).obj 0) : Transform P.obj Q.obj :=
  P.cap.thenMap ((Transform.forget x.val.snd).thenMap Q.back)

private theorem reduce_square {C : Theta.Cat} {A B U V R S : Pre C}
    (i : Transform A R) (j : Transform B S) (l : Transform A U) (r : Transform B V)
    (p : Transform R U) (q : Transform S V) (s : Transform U R)
    (f : Transform A B) (g : Transform R S)
    (a : i.thenMap p = l) (b : j.thenMap q = r)
    (d : Related (p.thenMap s) (Transform.id _)) (h : f.thenMap j = i.thenMap g) :
    Related (l.thenMap (s.thenMap (g.thenMap q))) (f.thenMap r) := by
  subst l r
  change Related _ ((f.thenMap j).thenMap q)
  rw [h]
  exact (d.pre i).post (g.thenMap q)

theorem represents {f : Arrow A B} (x : (P.lifts Q f).obj 0) :
    P.Represents Q f (P.evaluate Q x) := by
  have e : x.val.fst = f := x.property
  apply reduce_square P.replacement.inc Q.replacement.inc P.compare Q.compare P.back Q.back
    P.cap f.send (Transform.forget x.val.snd) P.square Q.square P.retract_homotopy
  exact (congrArg (fun p => (Arrow.send p).thenMap Q.replacement.inc) e.symm).trans
    (congrArg Transform.forget x.val.meet)

def choose (f : Arrow A B) : (P.lifts Q f).obj 0 :=
  Classical.choice (Pasting.Fillers.Acyclic.point (P.contractible Q f))

def action (f : Arrow A B) : Transform P.obj Q.obj :=
  P.evaluate Q (f := f) (P.choose Q f)

theorem action_represents (f : Arrow A B) : P.Represents Q f (P.action Q f) :=
  P.represents Q (f := f) (P.choose Q f)

theorem action_one : Related (P.action P (Arrow.id A)) (Transform.id _) :=
  P.unique P (P.action_represents P _) P.identity

theorem action_comp (f : Arrow A B) (g : Arrow B D) :
    Related (P.action R (f.seq g)) ((P.action Q f).thenMap (Q.action R g)) :=
  P.unique R (P.action_represents R _) (P.compose Q R (P.action_represents Q f)
    (Q.action_represents R g))

theorem action_criterion (f : Arrow A B) : Pointwise (P.action Q f) ↔ f.read.DK :=
  P.detects Q (P.action_represents Q f)

end Display
end
end WeakUnits.Cells.Native.Globular
