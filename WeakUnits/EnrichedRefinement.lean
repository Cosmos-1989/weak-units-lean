module
public import WeakUnits.WeakRetractionSpans
public import WeakUnits.StrictDiagramRefinement
public import WeakUnits.EnrichedLocalization

@[expose] public section

/-! # A single strict DK span for every small marked diagram of four-dimensional enrichments -/
namespace WeakUnits.Cells.Native.Enrichment.Reconstruction
open Ordinary (Relative RelFun DiagramSpan Change SingleRefinement Zigzag)
open Extraction (functor onMap)
noncomputable section
variable {n : Nat}
theorem inverse_weak (A : Category n) : (toInput A).DK := by
  apply (laws n).cancel (a := again A) (b := A) (c := again A)
    (f := toInput A) (g := fromInput A) (target_weak _)
  change ((toInput A).seq (fromInput A)).DK
  erw [to_from]
  exact identities n _

def restore (n : Nat) : Change ((reverse n).follow (functor n)) (.identity (relative n)) where
  val := toInput
  weak := inverse_weak
  natural {A B} f := by
    change (onMap (onFunctor f)).seq (toInput B) = (toInput A).seq f
    erw [square f]
    unfold conjugate
    erw [Functor.seq_assoc,Functor.seq_assoc,from_to,Functor.seq_id]

theorem single_refinement : SingleRefinement (relative 3) :=
  Globular.single_refinement.weakRetract (laws 3) (F := reverse 3) (G := functor 3) (restore 3)

variable {I : Relative.{0,0}} {A B : RelFun I (relative 3)}

theorem span_iff_towers :
    DiagramSpan A B ↔ Zigzag (A.follow (reverse 3)) (B.follow (reverse 3)) :=
  single_refinement.through (global 3).swap.diagrams

theorem span_iff_zigzag : DiagramSpan A B ↔ Zigzag A B :=
  ⟨DiagramSpan.zigzag, fun z => single_refinement z⟩

end
end WeakUnits.Cells.Native.Enrichment.Reconstruction
