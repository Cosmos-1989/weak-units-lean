module
public import WeakUnits.DirectThetaLocalization

@[expose] public section

/-! # The realization and its strict section on the directly defined target -/

namespace WeakUnits.Theta.Direct
open Site Positive Positive.Rect
open Pasting (WeakMap HEquiv)
open Ordinary (RelFun DiagramInverses Zigzag)
open Tamsamani (DetectsWeak)
open Cells.Algebraic
noncomputable section
variable {n : Nat}
open Rezk Rezk.Kan
open Ordinary (LocalizedInverses)
open Rewriting.Construction.Tower.Replacement (models)
open Cells.Native.FourNerve (real)

/-- The underlying presheaf and every component of a transformation
are unchanged by the two presentations of the tests. -/
def unpack (n : Nat) : RelFun (spaces n) (Multi.truncated n).source where
  obj X := ⟨X.val,(models_iff _).mp X.property⟩
  map f := f
  one _ := rfl
  mul _ _ := rfl
  weak {X Y} f := (weak_iff (X := X) (Y := Y) f).mp

def pack (n : Nat) : RelFun (Multi.truncated n).source (spaces n) where
  obj X := ⟨X.val,(models_iff _).mpr X.property⟩
  map f := f
  one _ := rfl
  mul _ _ := rfl
  weak {X Y} f := (weak_iff (X := ⟨X.val,(models_iff _).mpr X.property⟩)
    (Y := ⟨Y.val,(models_iff _).mpr Y.property⟩) f).mpr

theorem unpack_pack (n) : (unpack n).follow (pack n) = .identity _ := rfl

theorem pack_unpack (n) : (pack n).follow (unpack n) = .identity _ := rfl

def forward : RelFun source (spaces 4) := realize.follow (pack 4)

def backward : RelFun (spaces 4) source := (unpack 4).follow choose

theorem underlying (A : source.Obj) : (forward.obj A).val = real A.val := rfl

theorem detects : DetectsWeak forward ∧ DetectsWeak backward := by
  constructor
  · intro X Y f
    exact (weak_iff (X := forward.obj X) (Y := forward.obj Y) (forward.map f)).trans
      (reflects.1 f)
  intro X Y f
  exact (reflects.2 ((unpack 4).map f)).trans (weak_iff (X := X) (Y := Y) f).symm

theorem diagrams : DiagramInverses forward backward :=
  ⟨theta_diagrams.1,(theta_diagrams.2.pre (unpack 4)).post (pack 4)⟩

theorem localization : LocalizedInverses forward backward :=
  diagrams.localize_both laws (space_laws 4) ids (space_ids 4)

end
end WeakUnits.Theta.Direct
