module
public import WeakUnits.SumRealization

@[expose] public section

/-! # The canonical map from the disjoint union of realizations is an equivalence -/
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
open Pasting (HEquiv)
open Realization (Pointwise)

theorem back : ∃ a : Transform ((union F).real PUnit.unit) (target F),
    Pointwise a ∧ ((union F).label PUnit.unit).seq (arrow (site n) a) = label F PUnit.unit :=
  (Recognition.realization (fun _ => complete F) (fun _ => (coverage F).1)
    (coverage F).2).2 PUnit.unit

theorem agrees {a : Transform ((union F).real PUnit.unit) (target F)}
    (h : ((union F).label PUnit.unit).seq (arrow (site n) a) = label F PUnit.unit) :
    (jointLabel F).seq (arrow (site n) ((comparison F).thenMap a)) = jointLabel F := by
  calc
    _ = ((Raw.assemble (terms F)).seq ((union F).label PUnit.unit)).seq (arrow (site n) a) :=
      congrArg (fun v => Mor.seq v (arrow (site n) a)) (compare_labels F)
    _ = (Raw.assemble (terms F)).seq (label F PUnit.unit) :=
      congrArg (Raw.assemble (terms F)).seq h
    _ = _ := congrArg (fun v => Mor.seq v (jointLabel F)) (Raw.assemble_split (terms F))

theorem pointwise : Pointwise (comparison F) := by
  obtain ⟨a,e,d⟩ := back F
  obtain ⟨_,b,r,h,_⟩ := presented F
  obtain ⟨l,w⟩ := (Assembly.realized_iff _ _ (complete F)).mp (presented F)
  have sq : (Realization.insert (jointMark F)).seq
      (arrow (site n) (b.thenMap ((comparison F).thenMap a))) = jointLabel F :=
    (congrArg (fun v => Mor.seq v (arrow (site n) ((comparison F).thenMap a))) h).trans
      (agrees F d)
  have k := (Realization.pointwise_iff _ (complete F) l sq).mpr w
  exact fun t => HEquiv.cancel_right (e t) (HEquiv.cancel_left (r t) (k t))

end
end WeakUnits.Cells.Native.Union.Real
