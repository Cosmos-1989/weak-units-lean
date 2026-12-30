module
public import WeakUnits.FourPositiveDecoding

@[expose] public section

/-! # The concrete marking detects the arrow condition and the local preimage criterion -/
namespace WeakUnits.Cells.DefinitionSeven
open Ordinary (Relative RelFun DiagramInverses)
open Native.FourNerve
open Recursive
noncomputable section
open Native
open Rewriting.Construction.Tower.Replacement (withHoms)
open Rezk.Kan (RelativeIso)
open Theta.Positive
namespace Decode
variable {A B C : Four.{0}}
def KeepsMarks (u : Mor (nerve A) (nerve B)) : Prop :=
  ∀ i t, (marks A).has i t → (marks B).has i (((u.val _).app t))

theorem keeps_iff (u : Mor (nerve A) (nerve B)) :
    KeepsMarks u ↔ StrictMap.Unital (strictMap u) := by
  constructor
  · intro h
    apply unital_of_marked
    intro a i t e
    cases a
    change (marks B).has i ((((onNerve (strictMap u)).val _).app t))
    rw [onNerve_strictMap]
    exact h i t e
  · intro h
    have g : KeepsMarks (onNerve (strictMap u)) := (marked h).keep
    rw [onNerve_strictMap] at g
    exact g

theorem carries (r : Recursive A) (s : Recursive B) (u : Mor (nerve A) (nerve B)) :
    KeepsMarks u ↔ UpToUnits r s (strictMap u) :=
  (keeps_iff u).trans (r.upTo_iff_unital s _).symm

theorem local_test (r : Recursive A) (s : Recursive B) (u : Mor (nerve A) (nerve B)) :
    KeepsMarks u ↔ Hits s (strictMap u) :=
  (carries r s u).trans (r.upTo_iff_hits s _)

theorem preimage_test (r : Recursive A) (s : Recursive B) (u : Mor (nerve A) (nerve B)) :
    KeepsMarks u ↔ StrictMap.LocalUnits (strictMap u) :=
  (keeps_iff u).trans (StrictMap.unit_preimages _ r.coherent.has s.coherent)

end Decode
end
end WeakUnits.Cells.DefinitionSeven
