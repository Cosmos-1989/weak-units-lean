module
public import WeakUnits.TopDetection
public import WeakUnits.LocalizedInverses

@[expose] public section

/-! # Localization of arbitrary Θ-presheaves at the complete truncated tests -/

namespace WeakUnits.Theta.Positive.Models
open Site Entire SmallObject
open Pasting (Simp Map KanFibration TrivialFibration Truncated HEquiv)
open Outer (CompleteSegal)
open Realization (Pointwise)
open Rect.Multi (Top truncated)
noncomputable section
variable {n : Nat} {X Y Z T : Pre (theta n)}

open Ordinary (Relative RelFun Change Zigzag DiagramInverses LocalizedInverses)
open Rezk (WeakLaws)
open Rezk.Kan.MG (Ids)

abbrev spaces (n : Nat) := (truncated n).source

def ambient (n : Nat) : Relative.{1,0} where
  Obj := Pre (theta n)
  Hom := Transform
  one := Transform.id
  mul := Transform.thenMap
  left _ := rfl
  right _ := rfl
  assoc _ _ _ := rfl
  weak := Local

theorem laws (n : Nat) : WeakLaws (ambient n) where
  compose h k _ t := (k _ t).comp (h _ t)
  cancel h k _ t := HEquiv.cancel_left (h _ t) (k _ t)

theorem ids (n : Nat) : Ids (ambient n) := fun _ _ _ => ⟨Pasting.identity _,.refl _,.refl _⟩

theorem space_laws (n : Nat) : WeakLaws (spaces n) where
  compose h k x := (h x).comp (k x)
  cancel h k x := HEquiv.cancel_right (h x) (k x)

theorem space_ids (n : Nat) : Ids (spaces n) := fun _ _ => ⟨Pasting.identity _,.refl _,.refl _⟩

def reflection (n : Nat) : RelFun (ambient n) (spaces n) where
  obj A := ⟨obj A,model A⟩
  map f := map f
  one := map_id
  mul := map_seq
  weak f := (detects f).mp

def inclusion (n : Nat) : RelFun (spaces n) (ambient n) where
  obj A := A.val
  map f := f
  one _ := rfl
  mul _ _ := rfl
  weak _ h := of_pointwise h

def extend (n : Nat) : Change (.identity (ambient n)) ((reflection n).follow (inclusion n)) where
  val A := unit A
  weak := unit_local
  natural f := (natural f).symm

def restrict (n : Nat) : Change (.identity (spaces n)) ((inclusion n).follow (reflection n)) where
  val A := unit A.val
  weak A := on_model A.property
  natural f := (natural f).symm

theorem inverse (n : Nat) : DiagramInverses (reflection n) (inclusion n) :=
  ⟨fun _ u => (Zigzag.step (extend n)).pre u,.step (restrict n)⟩

theorem reverse (n : Nat) : DiagramInverses (inclusion n) (reflection n) :=
  ⟨fun _ u => (Zigzag.step (restrict n)).pre u,.step (extend n)⟩

theorem localized (n : Nat) : LocalizedInverses (reflection n) (inclusion n) :=
  (inverse n).localize_both (laws n) (space_laws n) (ids n) (space_ids n)

end
end WeakUnits.Theta.Positive.Models
