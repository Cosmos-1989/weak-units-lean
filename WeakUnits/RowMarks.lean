module
public import WeakUnits.ProbeNaturality
public import WeakUnits.ProductMarking

@[expose] public section

/-! # Column tests for a marked map from a horizontal row -/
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
open Boundary (Good under closed)
open Outer (Total CompleteSegal)
open Pasting.Over.Fields (Record)
variable {X T : Pre (wreath C)} {S : Support C} {Z : Simp}
    {A : Boundary (restrict W.step T) Z}

open Disks (globes)
open Boundary (Marked column_mem)
variable {D X T : Pre (theta (n+1))} {P : Space (site (n+1))}
    {A : Marking (globes (n+1)) P}
    {Y : Pre (theta n)} {Q : Space (site n)}
    {B : Marking (globes n) Q} {i j : Nat}

abbrev along (n i : Nat) := (row (site n) i).seq (boxes (site n))
abbrev horizontal (P : Space (site (n+1))) (i : Nat) := P.pull (along n i)

abbrev pieceLabel (p : Mor P (restrict (site (n+1)) D)) (i : Nat) :
    Mor (horizontal P i) (restrict (site n) (slice D i)) :=
  p.pull (along n i)

def Columns (A : Marking (globes (n+1)) P) (B : Marking (globes n) Q)
    (b : Mor Q (horizontal P i)) : Prop :=
  ∀ j : Fin n, ∀ t, B.has j t → ∀ s : Fin i, A.has j.succ
    ((Boundary.atColumn P (block i ((globes n).upper j)) s).app ((b.val _).app t))

theorem model_marks (k : CompleteSegal T) (j : Fin n)
    (t : ((slice T i).obj ((globes n).upper j)).obj m)
    (h : ∀ s : Fin i, Marked T j.succ ((T.act (column (block i ((globes n).upper j)) s)).app t)) :
    Marked (model k i) j (((toModel k i).val _).app t) := by
  let A := Boundary.closed (site (n+1)) T
  have g : Good A (Support.thetaSystem n).wreathSystem := Boundary.good k.fibrant _
  have v : Total (n+1) T A := k.complete
  let p := Boundary.Bundle.pack (T := fun _ => under T) (A.adjacent i) (fun _ => g.next)
  exact Marked.post (replace (family k i)) j (p.marked (fun _ => g.next) (fun _ => v.next)
    j (((project g i).val _).app t) h)

def onRow (i : Nat) (P : Space (site (n+1))) (T : Pre (theta (n+1))) :
    Map (P.maps (restrict (site (n+1)) T))
      ((horizontal P i).maps (restrict (site n) (slice T i))) :=
  Ran.pullMap (along n i) P _

theorem diagram (r : (P.maps (restrict (site (n+1)) T)).obj m) (i : Nat) :
    (Ran.res (row (axes n) i) _ _).app ((toRect P T).app r) =
      (positiveTest (horizontal P i) (slice T i)).app ((onRow i P T).app r) := by
  apply Ran.by_eval
  intro l q u t
  refine (Ran.eval_res (row (axes n) i) ((toRect P T).app r) q u t).trans ?_
  exact (Ran.eval_strict (rho (n+1)) r (q.post (Ran.parameters (row (axes n) i))) u t).trans
    (Ran.eval_strict (rho n) ((onRow i P T).app r) q u t).symm
end

end Row
end Positive
end WeakUnits.Theta
