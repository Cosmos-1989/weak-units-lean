module
public import WeakUnits.ZeroReplacement
public import WeakUnits.StringEquivalence

@[expose] public section

/-! # Homotopy invariance of the rectangular Segal maps under discrete-object replacement -/
namespace WeakUnits.Theta
open Site

open Pasting (Arrow Simp Map simplex)
variable {C : Cat} {X Y Z T : Pre C} {K L M : Simp} {x y : C.Obj} {n m k : Nat}

namespace Positive
open Strings Collapse.Wreath
variable {D : Cat} {W : Wide C} {V : Wide D} {F : Index V W}

open Pasting (KanFibration TrivialFibration KanObject HEquiv Homotopic Homotopy)

namespace Rect
noncomputable section
namespace Prolong
open Unital (outer)
open Pasting (SimpIso)
open Ran (identical)
variable {s t r : C.Obj} {a b d : Nat}

variable {R : Space (lattice C)} {Z : Simp} (O : Objects R Z)
open Ran.Strict (probe address)
open Unital.Ordinal (Vtx atVertex)

open Unital.Extension (fromPoint)
open Unital.Extension.Pin (unitStep)
open Pasting (StringDiagram)

open Pasting (discrete)
variable {I : Type} (B : Objects R (discrete I))

variable {T : Space (lattice C)} (f : Mor R T)

theorem vnatural (t : C.Obj) (i : Fin (a+1)) (z : (R.obj (a,t)).obj n) :
    ((f.val (0,t)).app ((vread R t i).app z)) =
      (vread T t i).app ((f.val (a,t)).app z) :=
  f.natural (x := (0,t)) (y := (a,t)) (Arrow.pick i,C.unit t)
    ⟨Increasing.of_hits fun i => Fin.elim0 i,trivial⟩ z

def between (a : Nat) (t : C.Obj) : StringDiagram.Hom (graph R a t) (graph T a t) where
  base := f.val (0,t)
  arrow _ := f.val (1,t)
  left _ z := (vnatural f t 0 z).symm
  right _ z := (vnatural f t 1 z).symm

theorem compare_read (a : Nat) (t : C.Obj) :
    (read R a t).thenMap (between f a t).map = (f.val (a,t)).thenMap (read T a t) :=
  Map.ext fun z => StringDiagram.Entry.ext (fun i => vnatural f t i z)
    (fun j => f.natural (x := (1,t)) (y := (a,t)) ((unitStep j).val,C.unit t)
      ⟨(unitStep j).property,trivial⟩ z)

abbrev KanRows (R : Space (lattice C)) := ∀ x, KanObject (R.obj x)

include B in
theorem change_graph {J : Type} (L : Objects T (discrete J)) (k : KanRows R) (l : KanRows T)
    (w : f.Weak) (a : Nat) (t : C.Obj) : HEquiv (between f a t).map :=
  (between f a t).equiv (k _) (l _) (fun _ => to_object B (k _) t _)
    (fun _ => to_object L (l _) t _) (w _) (fun _ => w _)

include B in
theorem replace_segal (k : KanRows R) (h : Segal R) : Segal (Ran.replace R) := by
  intro a t
  have w : Mor.Weak (Ran.eta R) := Ran.unit_id R
  have v := (h a t).comp
    (change_graph B (Ran.eta R) (replacedObjects B) k (Probes.object_kan (Ran.replaced k)) w a t)
  rw [compare_read] at v
  exact HEquiv.cancel_left (w _) v

abbrev rectified (R : Space (lattice C)) := extended (Ran.replace R)

include B in
theorem replace_spine (k : KanRows R) (h : Segal R) :
    ∀ S, (Ran.ground (rectified R)).Spinal S :=
  spinal (replacedObjects B) (Ran.replaced k) (replace_segal B k h)

end Prolong
end
end Rect

end Positive
end WeakUnits.Theta
