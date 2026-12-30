module
public import WeakUnits.RowModelSumMarks
public import WeakUnits.RowModelBijection
public import WeakUnits.RealizedCoproduct

@[expose] public section

/-! # A strict isomorphism of marked diagrams for a small coproduct of strict models -/
namespace WeakUnits.Cells.Native.Union.Real
open Theta Theta.Site Theta.Positive
open Cells.Native.Globular (Model Arrow)
open Disks (globes)
open Recognition (Fixed side)
noncomputable section
variable {n : Nat} {I : Type} (F : I → Model n)
def unpack : Marking.Hom (Decoding.weakUnits (obj F)) (jointMark F) where
  map := Raw.split (terms F)
  keep := by
    intro k t e
    let a := (Raw.onto (terms F) ((globes n).upper k) t).choose
    apply (reflects F a.1 k a.2).mp
    exact (Raw.onto (terms F) ((globes n).upper k) t).choose_spec.symm ▸ e

def pack : Marking.Hom (jointMark F) (Decoding.weakUnits (obj F)) where
  map := Raw.assemble (terms F)
  keep i t h := (reflects F t.1 i t.2).mpr h

def model : ModelFor (jointMark F) where
  obj := obj F
  encode := unpack F
  decode := pack F
  left := Marking.Hom.ext (Raw.split_assemble _)
  right := Marking.Hom.ext (Raw.assemble_split _)

theorem at_inclusion (i : I) :
    (Decoding.marked (inc F i)).seq (unpack F) =
      Assembly.Coproduct.injection (fun i => Decoding.weakUnits (F i)) i := by
  apply Marking.Hom.ext
  change ((inc F i).read.onNerve.mor PUnit.unit).seq (Raw.split (terms F)) = _
  rw [read_inc]
  exact Raw.incidence _ _

end
end WeakUnits.Cells.Native.Union.Real
