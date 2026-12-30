module
public import WeakUnits.CanonicalSumEquivalence

@[expose] public section

/-! # Descent of marked strict maps from all summands at once -/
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
open WeakUnits.Cells.Native.Globular (Arrow)
open Tower.Tensor (original)
variable {Y : Model n} (u : ∀ i, Arrow (F i) Y)

def copair : Raw.Map (union F) Y.val := Raw.desc (terms F) (fun i => (u i).read)

theorem copair_at (i : I) :
    (Raw.ι (terms F) i).seq (copair F u) = (u i).read :=
  Raw.factor (terms F) (fun i => (u i).read) i

def collect : Transform (target F) (Y.val.real PUnit.unit) :=
  Assembly.Sums.casesMap (fun i => (u i).send)

theorem on_component (i : I) (t : (theta n).Obj) (x : Raw.Shapes t (terms F i)) :
    ((copair F u).onNerve.atShape t).val PUnit.unit (Raw.combine (terms F) t ⟨i,x⟩) =
      ((u i).read.onNerve.atShape t).val PUnit.unit x :=
  (Tower.Strict.app_seq (Raw.ι (terms F) i) (copair F u) t PUnit.unit x).symm.trans
    (congrArg (fun p : Raw.Map (terms F i) Y.val => (p.onNerve.atShape t).val PUnit.unit x)
      (copair_at F u i))

theorem copair_square :
    (label F PUnit.unit).seq (arrow (site n) (collect F u)) =
      ((copair F u).onNerve.mor PUnit.unit).seq (Y.val.label PUnit.unit) := by
  apply Mor.ext
  intro t m z
  obtain ⟨⟨i,x⟩,rfl⟩ := Raw.onto (terms F) t z
  have a := congrArg (fun v => (Mor.val v t).app (m := m) x) (Raw.incidence (terms F) i)
  have b := congrArg (fun v => (Mor.val v t).app (m := m) x) (u i).natural
  exact (congrArg (((jointLabel F).seq (arrow (site n) (collect F u))).val t).app a).trans
    (b.trans (congrArg ((Y.val.label PUnit.unit).val t).app (on_component F u i t x).symm))

theorem desc_marked : (copair F u).Marked :=
  Recognition.marked _ (fun _ => collect F u) (fun _ => copair_square F u)
    (recognized F) (original Y.property)

def desc : Arrow (obj F) Y := Globular.Arrow.pack (desc_marked F u)

theorem desc_read : (desc F u).read = copair F u :=
  Globular.Arrow.read_pack (desc_marked F u)

end
end WeakUnits.Cells.Native.Union.Real
