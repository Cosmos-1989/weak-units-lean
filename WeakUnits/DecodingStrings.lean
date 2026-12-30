module
public import WeakUnits.DecodingColumns
public import WeakUnits.RelativeSpine
public import WeakUnits.NativeMorphism

@[expose] public section

/-! # Determining every string component from the suspended components -/
namespace WeakUnits.Cells.Native.Decoding
open Theta Theta.Site Theta.Strings Theta.Collapse.Wreath Theta.Positive
open Family.Mark
noncomputable section
variable {B C : Type} {n d w : Nat} {S : Signature B d w} {T : Signature C d w}
    {f : FaceMap S T} {A : Layer S} {L : Layer T} {h : d < w}
    {J : Cat} {W : Wide J} {X Y : Shape J} {x y : J.Obj} {a b c : B}
    {N : System A.next W} {M : System L.next W}
    (u : Map f (extend h N) (extend h M))
theorem column_value (h : d < w) (r : String N a X) (i : Fin X.len) :
    r.along h (Strings.column X i) (Boundary.column_mem W X i) =
      String.bead (N := N) (r.cell i) := by
  refine String.ext ?_ ?_
  · intro k l
    cases k with
    | zero => rfl
    | succ k =>
      obtain rfl := Nat.eq_zero_of_le_zero (Nat.le_of_succ_le_succ l)
      rfl
  intro j
  obtain rfl : j = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
  refine heq_of_eq ((r.singleton h (l := i.val) i.isLt
    (String.picked (Strings.column X i) (Boundary.column_mem W X i) (0 : Fin 1))).trans ?_)
  exact N.unit (r.cell i)

theorem push_column (r : String N a X) (i : Fin X.len) :
    String.bead (N := M) ((push u r).cell i) =
      String.bead (N := M) (cell u (X.slot i) _ (r.cell i)) := by
  exact (column_value h (push u r) i).symm.trans
    ((natural u r _ (Boundary.column_mem W X i)).symm.trans
      ((congrArg (push u) (column_value h r i)).trans (bead u _)))

theorem component (r : String N a X) (i : Fin X.len) :
    HEq ((push u r).cell i) (cell u (X.slot i) _ (r.cell i)) := by
  have e := congrArg (String.readBead M (X.slot i)) (push_column u r i)
  erw [String.decode,String.decode] at e
  exact (Sigma.mk.inj e).2

end
end WeakUnits.Cells.Native.Decoding
