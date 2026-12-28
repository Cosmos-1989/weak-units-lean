module
public import WeakUnits.WreathRealization
public import WeakUnits.AlgebraicComparison

@[expose] public section

/-! # Identity on the underlying grid and set diagrams in the two presentations -/

namespace WeakUnits.Theta.Direct
open Site Positive Positive.Rect
open Pasting (WeakMap HEquiv)
open Ordinary (RelFun DiagramInverses Zigzag Change)
open Tamsamani (DetectsWeak)
open Cells.Algebraic
noncomputable section
namespace Grid
open Rect.Multi (truncated model)
open Rect.Direct (models)
open Tamsamani.Recursive.Essential (tupleSets tuples_iff)

variable {n : Nat} {U : Pre (product n)}

theorem member :
    (Rect.Direct.Iterated n U ∧ Rect.Direct.TopDiscrete n U) ↔ (truncated n).member U := by
  rw [Multi.truncated_iff,Rect.Direct.iterated_iff]
  exact ⟨fun ⟨h,t⟩ => ⟨h,(Rect.Direct.topDiscrete_iff h).mp t⟩,
    fun ⟨h,t⟩ => ⟨h,(Rect.Direct.topDiscrete_iff h).mpr t⟩⟩

theorem weak {X Y : (models n).Obj} (f : (models n).Hom X Y) :
    (models n).weak f ↔ ∀ t, HEquiv (f.val t) :=
  forall_congr' fun t => Pasting.weakMap_detect
    ((Pasting.cylinder_iff _).mpr (object_kan (member.mp X.property).1.injective t))
    ((Pasting.cylinder_iff _).mpr (object_kan (member.mp Y.property).1.injective t))

def readGrid (n : Nat) : RelFun (models n) (truncated n).target where
  obj x := ⟨x.val,member.mp x.property⟩
  map f := f
  one _ := rfl
  mul _ _ := rfl
  weak {x y} f := (weak (X := x) (Y := y) f).mp

def writeGrid (n : Nat) : RelFun (truncated n).target (models n) where
  obj x := ⟨x.val,member.mpr x.property⟩
  map f := f
  one _ := rfl
  mul _ _ := rfl
  weak {x y} f := (weak (X := ⟨x.val,member.mpr x.property⟩)
    (Y := ⟨y.val,member.mpr y.property⟩) f).mpr

def readSets (n) : RelFun (tupleSets.{0} n) (Tamsamani.Recursive.Essential.sets n) where
  obj x := ⟨x.val,(tuples_iff _).mp x.property⟩
  map f := f
  one _ := rfl
  mul _ _ := rfl
  weak _ h := h

def writeSets (n) : RelFun (Tamsamani.Recursive.Essential.sets.{0} n) (tupleSets n) where
  obj x := ⟨x.val,(tuples_iff _).mpr x.property⟩
  map f := f
  one _ := rfl
  mul _ _ := rfl
  weak _ h := h

theorem grid_left : (readGrid n).follow (writeGrid n) = .identity _ := rfl
theorem grid_right : (writeGrid n).follow (readGrid n) = .identity _ := rfl
theorem sets_left : (readSets n).follow (writeSets n) = .identity _ := rfl
theorem sets_right : (writeSets n).follow (readSets n) = .identity _ := rfl

end Grid
end
end WeakUnits.Theta.Direct
