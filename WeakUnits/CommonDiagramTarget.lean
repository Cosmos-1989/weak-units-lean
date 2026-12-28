module
public import WeakUnits.DiagramSpan
public import WeakUnits.CellwiseSection

@[expose] public section

/-! # One jointly fibrant comparison target along a zigzag of complete diagrams -/

namespace WeakUnits.Cells.Algebraic
open Ordinary (Relative RelFun DiagramSpan Zigzag Change)
open Rewriting.Construction.Tower.Replacement
open Theta Theta.Indexed
noncomputable section
variable {I : Relative.{0,0}} {X Y Z : RelFun I models} {A B : RelFun I source}

abbrev diagram (X : RelFun I models) : CompleteDiagram I.toCategory := X.toFun

def asChange (h : Change X Y) : WeakChange (C := models) (diagram X) (diagram Y) :=
  ⟨h.val,h.weak,h.natural⟩

theorem across_changes (X : RelFun I models) (t : Zigzag Y Z) :
    JointSite.HasMap (diagram X).fibrant (diagram Y).packed ↔
      JointSite.HasMap (diagram X).fibrant (diagram Z).packed := by
  induction t with
  | step p =>
    exact JointSite.across (diagram X).inj
      (JointSite.transform (CompleteDiagram.change _ _ (asChange p)))
      (JointSite.pointwise _ (CompleteDiagram.weak _ _ (asChange p)))
  | refl => exact Iff.rfl
  | rev _ h => exact h.symm
  | join _ _ h k => exact h.trans k

theorem one_target (t : Zigzag X Y) :
    Nonempty (CompleteDiagram.Comparison (diagram Y) (diagram X).common) := by
  have e := (across_changes X t).mp ⟨Positive.Row.replace _,Positive.Row.replace_equiv _⟩
  obtain ⟨f,w⟩ := e
  exact ⟨⟨JointSite.rows f,fun _ _ => w _⟩⟩

theorem recognized_diagrams (A : Fin 2 → RelFun I source) (X : RelFun I models)
    (h : ∀ j, Zigzag X ((A j).follow realize)) :
    ∃ M : RelFun I source, ∀ j, Nonempty (Change M (A j)) := by
  let K := diagram X
  let s : ∀ j, CompleteDiagram.Comparison (recDiagram (A j).toFun).realized K.common :=
    fun j => Classical.choice (one_target (h j))
  let b (j) := (recDiagram (A j).toFun).labelled (s j)
  have k : ∀ j a, ComponentComparison ((b j).mark a) :=
    fun j a => canonical_comparison ((A j).obj a).property.recursive ((s j).present a)
  have p : PresentsEach K.target :=
    fun a => ⟨K.source a,(K.obj a).property.1,(K.obj a).property.2,⟨K.present a⟩⟩
  exact relative_span A (JointSite.injective K.inj) p b k

end
end WeakUnits.Cells.Algebraic
