module
public import WeakUnits.InvertibleCompletion
public import WeakUnits.RealizationAdjunction

@[expose] public section

/-! # Completion after functorially marking all equivalence vertices -/
namespace WeakUnits.Theta
open Site

open Pasting (Arrow Simp Map simplex)
variable {C : Cat} {X Y Z T : Pre C} {K L M : Simp} {x y : C.Obj} {n m k : Nat}

namespace Positive
open Strings Collapse.Wreath
variable {D : Cat} {W : Wide C} {V : Wide D} {F : Index V W}

variable {P Q R G H : Space W}
open Pasting (KanFibration TrivialFibration KanObject HEquiv Homotopic Homotopy)

open Outer (CompleteSegal)
open Disks (globes)
namespace Realization
noncomputable section
variable {X Y T : Pre (theta n)} {P Q : Space (site n)}
    {A : Marking (globes n) P} {B : Marking (globes n) Q}

namespace Lambda
open Outer.GlobeInverse renaming lift → forceMap
open Outer.GlobeInverse (marks exact_marks local_inclusion)

def obj (X : Pre (theta n)) := Completion.obj (marks X).attach

def map (f : Transform X Y) : Transform (obj X) (obj Y) := Completion.map (forceMap f).push

def unit (X : Pre (theta n)) : Transform X (obj X) :=
  (marks X).inclusion.thenMap (Completion.unit _)

theorem complete (X : Pre (theta n)) : CompleteSegal (obj X) :=
  Completion.complete _

theorem natural (f : Transform X Y) :
    (unit X).thenMap (map f) = f.thenMap (unit Y) :=
  congrArg (marks X).inclusion.thenMap (Completion.natural (forceMap f).push)

theorem map_id (X : Pre (theta n)) : map (Transform.id X) = Transform.id (obj X) := by
  change Completion.map (Marks.Hom.identity (marks X)).push = _
  rw [Marks.Hom.unit,Completion.map_id]
  rfl

theorem map_seq (f : Transform X Y) (g : Transform Y T) :
    map (f.thenMap g) = (map f).thenMap (map g) := by
  change Completion.map ((forceMap f).seq (forceMap g)).push = _
  rw [Marks.Hom.comp,Completion.map_seq]
  rfl

theorem trivial (X : Pre (theta n)) (k : CompleteSegal T) :
    TrivialFibration ((unit X).into T) :=
  Pasting.TrivialFibration.seq (Completion.universal _ k) (Outer.GlobeInverse.trivial _ k)

theorem equivalence (X : Pre (theta n)) : Local (unit X) :=
  fun _ k => HEquiv.of_trivial (trivial _ k)

theorem pointwise (k : CompleteSegal X) : Pointwise (unit X) :=
  (equivalence _).pointwise k (complete _)

theorem detects (f : Transform X Y) : Local f ↔ Pointwise (map f) := by
  constructor
  · intro k
    have e := k.comp (equivalence Y)
    rw [← natural] at e
    exact (Local.cancel_left (equivalence X) e).pointwise (complete X) (complete Y)
  intro k
  have e := (equivalence X).comp k.local
  rw [natural] at e
  exact Local.cancel_right (equivalence Y) e

end Lambda
end
end Realization
end Positive
end WeakUnits.Theta
