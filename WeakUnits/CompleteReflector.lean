module
public import WeakUnits.CompletionGenerators

@[expose] public section

/-! # Functorial complete Segal replacement and its enriched universal property -/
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

namespace Completion
open Entire SmallObject
open Outer
open Disks (pair)

def obj (X : Pre (theta n)) := Fill.obj (tests n) X

def map (f : Transform X Y) : Transform (obj X) (obj Y) := Fill.map (tests n) f

def unit (X : Pre (theta n)) : Transform X (obj X) := Fill.η (tests n) X

theorem complete (X : Pre (theta n)) : CompleteSegal (obj X) :=
  criterion (Fill.fibrant _ _) (Fill.extends_all _ _)

theorem map_id (X : Pre (theta n)) : map (Transform.id X) = Transform.id (obj X) :=
  Fill.map_id _ _

theorem map_seq (f : Transform X Y) (g : Transform Y T) :
    map (f.thenMap g) = (map f).thenMap (map g) :=
  Fill.map_seq _ _ _

theorem natural (f : Transform X Y) :
    (unit X).thenMap (map f) = f.thenMap (unit Y) := Fill.natural _ _

theorem mono (X : Pre (theta n)) : Mono (unit X) := Fill.mono _ _

theorem universal (X : Pre (theta n)) (k : CompleteSegal T) :
    TrivialFibration ((unit X).into T) := Fill.universal _ _ k.fibrant.injective (valid k)

theorem equivalence (X : Pre (theta n)) : Local (unit X) :=
  fun _ k => HEquiv.of_trivial (universal _ k)

theorem preserves_iff (a : Transform X Y) : Local (map a) ↔ Local a := by
  constructor
  · intro h
    apply Local.cancel_right (equivalence Y)
    rw [← natural]
    exact (equivalence X).comp h
  intro h
  apply Local.cancel_left (equivalence X)
  rw [natural]
  exact h.comp (equivalence Y)

/-- The reflector for any finite number of iterations. -/
theorem functorial (n : Nat) :
    ∃ (R : Pre (theta n) → Pre (theta n))
      (F : ∀ {X Y}, Transform X Y → Transform (R X) (R Y))
      (e : ∀ X, Transform X (R X)),
      (∀ X, F (Transform.id X) = Transform.id (R X)) ∧
      (∀ {X Y Z} (f : Transform X Y) (g : Transform Y Z), F (f.thenMap g) = (F f).thenMap (F g)) ∧
      (∀ {X Y} (f : Transform X Y), (e X).thenMap (F f) = f.thenMap (e Y)) ∧
      (∀ X, Mono (e X)) ∧ (∀ X, CompleteSegal (R X)) ∧
      ∀ X T, CompleteSegal T → TrivialFibration ((e X).into T) :=
  ⟨obj,map,unit,map_id,map_seq,natural,mono,complete,fun X _ => universal X⟩

end Completion
end
end Realization
end Positive
end WeakUnits.Theta
