module
public import Geometry.MarkedPairChanges

@[expose] public section

/-! # A common test of source equivalences in all three marked mapping bifunctors -/
namespace WeakUnits.Geometry.Sites.MarkedCompletion.Bivariant
open CategoryTheory Opposite
open Theta Theta.Site Theta.Positive
open Disks (globes)
noncomputable section
variable {n : ℕ}
variable {a b : Pairs n} {X Y : PositiveDiagram n}
open Presented (completeTheta)

structure Test (F : Pairs n ⥤ SSet.{0}) where
  comparison : mappings n ⟶ F
  equiv : ∀ a, Equivalent (comparison.app a)

def validTest (n : ℕ) : Test (labels n) :=
  ⟨projection n,fun a => (comparisons a).project⟩

def positiveTest (n : ℕ) : Test (positive n) :=
  ⟨toPositive n,fun a => (comparisons a).positive⟩

def pureTest (n : ℕ) : Test (onPure n) :=
  ⟨toPositive n ≫ toPure n,fun a => (comparisons a).pure⟩

def gridTest (n : ℕ) : Test (onRows n) :=
  ⟨projection n ≫ directly n,fun a => (comparisons a).grid⟩

def atTarget (f : X ⟶ Y) (T : Targets n) :
    (⟨op Y,T⟩ : Pairs n) ⟶ ⟨op X,T⟩ := ⟨f.op,𝟙 T⟩

theorem atTarget_map (f : X ⟶ Y) (T : Targets n) :
    (mappings n).map (atTarget f T) = pre ((realization n).map f) T.obj :=
  SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun _ => Transform.ext fun _ _ _ => rfl

namespace Test
variable {F : Pairs n ⥤ SSet.{0}} (e : Test F)
include e

theorem change (f : a ⟶ b) (w : changes n f) : Equivalent (F.map f) :=
  (transfer e.comparison e.equiv f).mp (mapping_change f w)

theorem detects (f : X ⟶ Y) :
    sourceWeak n f ↔ ∀ T : Targets n, Equivalent (F.map (atTarget f T)) := by
  rw [source_test]
  refine forall_congr' fun T => ?_
  rw [← atTarget_map,← transfer e.comparison e.equiv]
  have k : Complete T.obj := T.property
  rw [atTarget_map]
  exact ⟨fun w => equivalent (Small.equivalence.mp
    ((Small.weak_between _ (Fibrant.mapping k.1 _) (Fibrant.mapping k.1 _)).mp w)),
    Equivalent.weak⟩

end Test

end
end WeakUnits.Geometry.Sites.MarkedCompletion.Bivariant
