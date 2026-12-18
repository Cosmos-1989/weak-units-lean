module
public import WeakUnits.EquivalenceClasses

@[expose] public section

/-! # Dwyer–Kan detection of local equivalences before outer completion -/
namespace WeakUnits.Theta
open Site

open Pasting (Arrow Simp Map simplex)
variable {C : Cat} {X Y Z T : Pre C} {K L M : Simp} {x y : C.Obj} {n m : Nat}

namespace Positive
open Strings Collapse.Wreath
variable {D : Cat} {W : Wide C} {V : Wide D} {F : Index V W}

namespace Outer
noncomputable section
open Pasting (KanFibration KanObject TrivialFibration)
open Pasting.Arc (Still Rel atEnd)
open Boundary
variable {X : Pre (wreath C)} {Z : Simp} {A : Boundary (restrict W.step X) Z}

namespace DK
open Action (hom atPair pairFor pair_iff)
open Pasting (HEquiv SimpIso Homotopy Homotopic)
open Unital (outer)
open Unital.Repetition (ground)
variable {X Y T : Pre (wreath C)} (f : Transform X Y) {S : Support C}
    {a b : (ob X).obj 0}

open Transport (arrows left right)
open Pasting.Arc (fibre to_fibre from_fibre)
variable {A : Boundary (restrict W.step X) Z} {s t u : (arr X).obj 0}

open Unital.Mosaic.Flow.Travel (unit_test)
open Unital.Change (InnerComplete)
open Realization (Local Pointwise)
open Realization.Completion (complete map)
variable {X Y T : Pre (theta (n+1))} (f : Transform X Y)
    {a b : (ob (C := theta n) X).obj 0}

abbrev η (X : Pre (theta (n+1))) := Realization.Completion.unit X

theorem moves (a : (ob (C := theta n) X).obj 0) :
    sends (map f) (sends (η X) a) = sends (η Y) (sends f a) :=
  SmallObject.apply_eq (Realization.Completion.natural f) a

theorem square_hom (a b : (ob (C := theta n) X).obj 0) (s : (theta n).Obj) :
    (((onHom (η X) a b).val s).thenMap
      ((onHomAt (map f) (moves f a) (moves f b)).val s)) =
      ((onHom f a b).val s).thenMap ((onHom (η Y) (sends f a) (sends f b)).val s) := by
  apply Map.ext
  intro m v
  exact Subtype.ext (SmallObject.apply_eq (Realization.Completion.natural f) v.val)

variable (k : SegalFibrant (Support.thetaSystem (n+1)) X)
    (l : SegalFibrant (Support.thetaSystem (n+1)) Y)
    (c : InnerComplete X) (d : InnerComplete Y)
include k l c d

theorem hom_after_completion (a b : (ob (C := theta n) X).obj 0) :
    Pointwise (onHomAt (map f) (moves f a) (moves f b)) ↔ Pointwise (onHom f a b) := by
  have p := (unit_test k c).2 a b
  have q := (unit_test l d).2 (sends f a) (sends f b)
  constructor
  · intro e s
    exact HEquiv.cancel_right (q s) ((square_hom f a b s) ▸ ((p s).comp (e s)))
  intro e s
  exact HEquiv.cancel_left (p s) ((square_hom f a b s).symm ▸ ((e s).comp (q s)))

def UpToEquivalence := ∀ y : (ob (C := theta n) Y).obj 0, ∃ x, Equivalent Y (sends f x) y

theorem segal_local_iff : Local f ↔ UpToEquivalence f ∧ FullyFaithful f := by
  rw [Realization.Completion.detects,
    dense_square (map f) (α := sends (η X)) (β := sends (η Y)) (u := sends f) (moves f)
      (complete X) (complete Y) (unit_test k c).1 (unit_test l d).1]
  exact and_congr (forall_congr' fun _ => exists_congr fun _ => (completion_classes l d).symm)
    (forall_congr' fun a => forall_congr' fun b => hom_after_completion f k l c d a b)

end DK
end
end Outer

end Positive
end WeakUnits.Theta
