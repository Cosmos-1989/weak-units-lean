module
public import WeakUnits.PartitionCoverage
public import WeakUnits.CanonicalCoverage
public import WeakUnits.OccupiedSummands
public import WeakUnits.FiniteRealization

@[expose] public section

/-! # The componentwise realization label on a disjoint union -/
namespace WeakUnits.Cells.Native.Union.Real
open Theta Theta.Site Theta.Strings Theta.Collapse.Wreath Theta.Positive
open Recognition (LabelSquare Covers)
open Pasting (Partition)
open Outer (CompleteSegal)
open Rect.Multi (Top)
open WeakUnits.Cells.Native.Globular (Model)
noncomputable section
variable {I : Type} {n : Nat}
variable (F : I → Model n)
abbrev terms (i : I) : Globular n := (F i).val
abbrev union : Globular n := Raw.sum (terms F)
abbrev part (i : I) := (terms F i).real PUnit.unit
abbrev target := Assembly.fullSum (part F)

def label : Recognition.Family (union F) (fun _ => target F) :=
  fun _ => (Raw.split (terms F)).seq (Assembly.sumMap (fun i => (terms F i).label PUnit.unit))

def square (i : I) :
    LabelSquare (Raw.ι (terms F) i) (terms F i).label (label F) where
  app _ := Assembly.includeSum (part F) i
  commutes a := by
    apply Mor.ext
    intro t m x
    have e := congrArg (fun u => (Mor.val u t).app (m := m) x) (Raw.incidence (terms F) i)
    exact congrArg ((Assembly.sumMap (fun i => (terms F i).label PUnit.unit)).val t).app e.symm

theorem pieces : Pieces (square F) := by
  intro t
  constructor
  · intro m b y
    exact ⟨⟨y.1,PUnit.unit⟩,y.2,rfl⟩
  · rintro m ⟨i,a⟩ ⟨j,b⟩ x y e
    have h : i = j := congrArg (fun v : Σ _ : PUnit, ((target F).obj t).obj m => v.2.1) e
    cases h
    rfl
  · rintro ⟨i,a⟩ m x y e
    exact eq_of_heq (Sigma.mk.inj e).2

theorem complete : CompleteSegal (target F) :=
  Assembly.Sums.complete_sum (fun i => (terms F i).complete _)

theorem coverage : Top (target F) ∧ Covers (union F) (label F) := by
  have w := (Raw.diagram (terms F)).forms.coverage
    (fun i => (terms F i).complete)
    (fun i => Recognition.truncated (F i).property)
    (fun i => Recognition.canonical (F i).property) (fun _ => complete F) (pieces F)
  exact ⟨w.1 PUnit.unit,w.2⟩

theorem recognized : Recognition.Recognized (union F) (label F) :=
  Recognition.recognize (fun _ => complete F) (fun _ => (coverage F).1) (coverage F).2

end
end WeakUnits.Cells.Native.Union.Real
