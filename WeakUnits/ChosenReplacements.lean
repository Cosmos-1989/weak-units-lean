module
public import WeakUnits.ReplacementLocalizations
public import WeakUnits.DisplayedRealization
public import WeakUnits.EnrichedGridComparison

@[expose] public section

/-! # One labelled replacement per tower, in every simplicial degree -/
namespace WeakUnits.Cells.Native.Globular.Replacement
open Theta Theta.Site Theta.Positive
open Rect.Multi (truncated)
open Rezk.Kan
open Tamsamani Transfer
open Ordinary (Relative RelFun Change)
noncomputable section
variable {n m k l : Nat} {A B D : Model n}

namespace Chosen

abbrev Choice (n : Nat) := ∀ A : Model n, Replacement A
variable (R : Choice n)

def recursiveChoice (n : Nat) : Choice n := fun A => (recursive A).replacement

def arrows (k : Nat) : Relative.{1,0} where
  Obj := Model n
  Hom X Y := (hom (R X) (R Y)).obj k
  one X := one (R X) k
  mul := mul
  left := left
  right := right
  assoc := assoc
  weak f := (Arrow.read f.fst).DK

def includeAll (k : Nat) : RelFun (arrows R k) (category n k) where
  obj A := ⟨A, R A⟩
  map f := f
  one _ := rfl
  mul _ _ := rfl
  weak _ h := h

abbrev drop (k : Nat) := (includeAll R k).follow (down n k)
abbrev eval (k : Nat) := (includeAll R k).follow (evaluate n k)

def operator (s : Delta k l) : RelFun (arrows R l) (arrows R k) where
  obj A := A
  map {A B} f := (hom (R A) (R B)).act (Coordinates.ordinal s) f
  one _ := rfl
  mul _ _ := reindex _ _ _
  weak _ h := h

theorem drop_natural (s : Delta k l) :
    (operator R s).follow (drop R k) = drop R l := rfl

theorem eval_natural (s : Delta k l) :
    (operator R s).follow (eval R k) =
      (eval R l).follow (Enriched.operator (truncated n).contains s) := rfl

def change (k : Nat) : Change (((drop R k).follow (realization n)).follow
    (Parameters.enter (truncated n).contains (Pasting.simplex k))) (eval R k) :=
  ⟨fun A => Parameters.const _ (R A).inc,fun A _ => (R A).weak,fun f => f.meet⟩

theorem units (k : Nat) : MG.Ids (arrows R k) := identities n

end Chosen
end
end WeakUnits.Cells.Native.Globular.Replacement
