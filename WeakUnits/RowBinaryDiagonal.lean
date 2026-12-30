module
public import WeakUnits.RowEndpointUniversal
public import WeakUnits.NativeBinary

@[expose] public section

/-! # The outer edge of a binary string computes the original horizontal product -/
namespace WeakUnits.Cells.Native.ModelFor.RowProduct
open Theta Theta.Site Theta.Strings Theta.Positive
open Cells.Native.Globular (Model Arrow)
open ModelFor.Horizontal (root face marks atLevel alongFace)
open ModelFor.Spine (zero Leg vertexAt)
open Unital.Blocks (pick)
open Disks (globes)
noncomputable section
variable {n : Nat} {A : Layer (initial (n+1))} {W : Tower (n+1) A.next n} {h : 0 < n+1}
    (r : (Tower.step h A W).Recursive)
    {x y z : A.X PUnit.unit} {s t : (theta n).Obj}
    {P : Space (site n)} {D : Marking (globes n) P}
open ModelFor.Horizontal (diagram)
open ModelFor.Spine (asLeg asLeg_inj asLeg_face)
open Shift.Homs (H)
variable {U T : Model n}
open ModelFor.Endpoints (hom inc name source target edge as_name)
open Unital.Extension.Pin (segment unitStep)
open Rect.Prolong.Tables (Face)
open ModelFor.Spine (act Value edgeAt)
variable (p : Arrow U (hom r x y)) (q : Arrow U (hom r y z))
def diagonal : Face 1 2 := segment 0 2 (by decide)

theorem diagonal_value (v : (W.system.atShape t).X (bd x y))
    (w : (W.system.atShape t).X (bd y z)) :
    act (X := root r) (t := t) diagonal (String.bin (N := W.system) v w) =
      String.bead (N := W.system) ((W.system.atShape t).op (high h x y z) v w) := by
    have d : Rect.uniform diagonal.val ((theta n).unit t) = leg t .out := by
      refine Theta.Hom.ext ?_ (fun _ _ _ _ => rfl)
      apply Pasting.Arrow.ext
      intro i hi
      cases i with
      | zero => rfl
      | succ i =>
        have : i = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_succ_le_succ hi)
        subst i
        rfl
    refine Eq.trans ?_ (String.outside (N := W.system) v w h)
    let u : {a : Theta.Hom (Rect.block 1 t) (rep t 2) // (site n).step.has a} :=
      ⟨Rect.uniform diagonal.val ((theta n).unit t),
        diagonal.property,fun _ _ _ => (site n).unit t⟩
    let g (a : {a : Theta.Hom (Rect.block 1 t) (rep t 2) // (site n).step.has a}) :=
      (String.bin (N := W.system) v w).along h a.val a.property
    exact congrArg g (show u = ⟨leg t .out,Family.Mark.positive_leg (site n) t .out⟩ from
      Subtype.ext d)

end
end WeakUnits.Cells.Native.ModelFor.RowProduct
