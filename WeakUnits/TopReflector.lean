module
public import WeakUnits.TopGenerators

@[expose] public section

/-! # Functorial replacement into complete Θ-models with zero-truncated top fibres -/

namespace WeakUnits.Theta.Positive.Models
open Site Entire SmallObject
open Pasting (Simp Map KanFibration TrivialFibration Truncated HEquiv)
open Outer (CompleteSegal)
open Realization (Pointwise)
open Rect.Multi (Top truncated)
noncomputable section
variable {n : Nat} {X Y Z T : Pre (theta n)}

def obj (X : Pre (theta n)) := Fill.obj (tests n) X

def map (a : Transform X Y) : Transform (obj X) (obj Y) := Fill.map (tests n) a

def unit (X : Pre (theta n)) : Transform X (obj X) := Fill.η (tests n) X

theorem model (X : Pre (theta n)) : Model (obj X) :=
  criterion (Fill.fibrant _ _) (Fill.extends_all _ _)

theorem map_id (X : Pre (theta n)) : map (Transform.id X) = Transform.id (obj X) :=
  Fill.map_id _ _

theorem map_seq (a : Transform X Y) (b : Transform Y Z) :
    map (a.thenMap b) = (map a).thenMap (map b) :=
  Fill.map_seq _ _ _

theorem natural (a : Transform X Y) :
    (unit X).thenMap (map a) = a.thenMap (unit Y) := Fill.natural _ _

theorem mono (X : Pre (theta n)) : Mono (unit X) := Fill.mono _ _

/-- The unit induces a trivial fibration of simplicial mapping spaces
against every target satisfying the original geometric conditions. -/
theorem universal (X : Pre (theta n)) (k : Model T) :
    TrivialFibration ((unit X).into T) :=
  Fill.universal _ _ k.1.fibrant.injective (valid k)

def Local (a : Transform X Y) : Prop := ∀ T, Model T → HEquiv (a.into T)

theorem unit_local (X : Pre (theta n)) : Local (unit X) :=
  fun _ k => HEquiv.of_trivial (universal _ k)

theorem preserves_iff (a : Transform X Y) : Local (map a) ↔ Local a := by
  have h (T : Pre (theta n)) :
      ((map a).into T).thenMap ((unit X).into T) =
        ((unit Y).into T).thenMap (a.into T) :=
    congrArg (fun j => j.into T) (natural a)
  constructor
  · intro k T t
    apply HEquiv.cancel_left (unit_local Y _ t)
    rw [← h T]
    exact (k _ t).comp (unit_local X _ t)
  intro k T t
  apply HEquiv.cancel_right (unit_local X _ t)
  rw [h T]
  exact (unit_local Y _ t).comp (k _ t)

end
end WeakUnits.Theta.Positive.Models
