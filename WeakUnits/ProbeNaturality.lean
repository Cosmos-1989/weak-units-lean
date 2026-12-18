module
public import WeakUnits.RectangularProbe

@[expose] public section

/-! # Invariance of the rectangle tests under independent equivalences of all three diagrams -/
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

variable {q : Mor Q (restrict (site n) Y)}
    (a : Transform X Y) (b : Mor Q P) (c : Transform T L)
    (e : b.seq (p.seq (arrow (site n) a)) = q)
    (w : ∀ x, HEquiv (a.val x)) (u : b.Weak)
    (v : ∀ x, HEquiv (c.val x)) (can : ∀ x, KanObject (T.obj x)) (l : CompleteSegal L)

include e w u v can l

theorem narrow (z : HEquiv (inject (probe q L))) : HEquiv (inject (probe p T)) := by
  apply (inject_iff (f := probe p T) (g := probe p L)
    (Ran.coeff (P := whole X) (axesFull n) (p.pull (rho n)) (asMor c))
    (Ran.post_equiv _ v can (object_kan l.fibrant.injective))
    (Ran.post_equiv _ (fun _ => v _) (fun _ => can _)
      (fun _ => object_kan l.fibrant.injective _))).mpr
  apply (bridge_inject (f := probe p L) (g := probe q L)
    (Ran.change_source (P := whole X) (Q := whole L) (R := whole Y) (axesFull n)
      (p.pull (rho n)) (a := asMor a) (b := b.pull (rho n)) (p' := q.pull (rho n))
      (congrArg (fun r => Mor.pull r (rho n)) e))
    (Ran.pre_equiv (a := asMor a) w (object_kan l.fibrant.injective))
    (Ran.pre_equiv (a := b.pull (rho n)) (fun _ => u _)
      (fun _ => object_kan l.fibrant.injective _))).mpr
  exact z

theorem hits (r : (P.maps (restrict (site n) T)).obj m)
    (z : (probe q L).saturation.has ((positiveTest Q L).app
      ((b.into _).app ((arrow (site n) c).out P |>.app r)))) :
    (probe p T).saturation.has ((positiveTest P T).app r) := by
  apply (image_iff (f := probe p T) (g := probe p L)
    (Ran.coeff (P := whole X) (axesFull n) (p.pull (rho n)) (asMor c))
    (Ran.post_equiv _ v can (object_kan l.fibrant.injective))
    (Ran.post_equiv _ (fun _ => v _) (fun _ => can _)
      (fun _ => object_kan l.fibrant.injective _)) _).mp
  apply (bridge_image (f := probe p L) (g := probe q L)
    (Ran.change_source (P := whole X) (Q := whole L) (R := whole Y) (axesFull n)
      (p.pull (rho n)) (a := asMor a) (b := b.pull (rho n)) (p' := q.pull (rho n))
      (congrArg (fun r => Mor.pull r (rho n)) e))
    (Ran.pre_equiv (a := asMor a) w (object_kan l.fibrant.injective))
    (Ran.pre_equiv (a := b.pull (rho n)) (fun _ => u _)
      (fun _ => object_kan l.fibrant.injective _)) _).mp
  refine (congrArg (probe q L).saturation.has ?_).mp z
  apply Ran.by_eval
  intro i t g x
  refine (Ran.eval_strict (rho n) _ t g x).trans ?_
  let f := t.hom 0 i (Nat.zero_le _) (Nat.le_refl _)
  exact (c.natural ((rho n).map f.val) _).symm.trans
    (congrArg (c.val _).app (Ran.eval_strict (rho n) r t g ((b.val _).app x)).symm)
end

end Row
end Positive
end WeakUnits.Theta
