module
public import WeakUnits.SumLabelling
public import WeakUnits.ProductRealization

@[expose] public section

/-! # Preservation of weak units by the strict summand inclusions -/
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
open Tower.Tensor (original)

def obj : Model n := ⟨union F,(recognized F).recursive⟩

theorem marked (i : I) : (Raw.ι (terms F) i).Marked :=
  Recognition.marked _ (square F i).app (square F i).commutes
    (original (F i).property) (recognized F)

def inc (i : I) : Globular.Arrow (F i) (obj F) := Globular.Arrow.pack (marked F i)

theorem read_inc (i : I) : (inc F i).read = Raw.ι (terms F) i :=
  Globular.Arrow.read_pack (marked F i)

def comparison : Transform (target F) ((union F).real PUnit.unit) :=
  Assembly.Sums.casesMap (fun i => (inc F i).send)

theorem square_exact (i : I) :
    (Assembly.includeSum (part F) i).thenMap (comparison F) = (inc F i).send := rfl

abbrev jointMark := Assembly.marks (fun i => (terms F i).marks PUnit.unit)

abbrev jointLabel := Assembly.sumMap (fun i => (terms F i).label PUnit.unit)

theorem compare_labels :
    (jointLabel F).seq (arrow (site n) (comparison F)) =
      (Raw.assemble (terms F)).seq ((union F).label PUnit.unit) := by
  apply Mor.ext
  rintro t m ⟨i,x⟩
  have d := (inc F i).natural
  rw [read_inc] at d
  exact congrArg (fun u => (Mor.val u t).app (m := m) x) d

theorem presented : Assembly.Realized (jointMark F) (jointLabel F) :=
  (Assembly.realized_iff _ _ (complete F)).mpr
    ⟨Assembly.valid_sum _ _ (fun i => Realization.marked ((terms F i).marks _)),
     Assembly.presents_sum _ _ _ (fun i => Realization.presents ((terms F i).marks _))⟩

end
end WeakUnits.Cells.Native.Union.Real
