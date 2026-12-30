module
public import WeakUnits.NaturalCompositionSquare
public import WeakUnits.TowerLabelSquare

@[expose] public section

/-! # Images of cells and natural constant maps in a hom object -/
namespace WeakUnits.Cells.Native.Tower.Tensor.Coherent
open Theta Theta.Site Theta.Strings Theta.Collapse.Wreath Theta.Positive
open Pasting (HEquiv Homotopic)
open Coord
noncomputable section
variable {B : Type} {d n w : Nat} {S : Signature B d w} {A : Layer S} {a : B}
    {U : Tower w A.next n} {h : d < w} {x : A.X a}
variable (D : Binary h U a)
open Realization (realize send)
open Labels.Arrays (pairAt table Closed strict_value)
open Disks (globes)
open RealizedProduct (Same)
variable (r : U.Recursive) {P : Space (site n)} {M : Marking (globes n) P}
variable {C : Type} {T : Signature C d w} {A' : Layer T}
    {q : FaceMap S T} {F : Step q A A'} {V : Tower w A'.next n}
    {p : Strict F.next U V} (e : p.Marked) (s : V.Recursive) (E : Binary h V (q.map a))
    {i j k : A.X a}
open Labels (arrowAt)

open RealizedProduct (fixed fixed_post)

abbrev image (p : Strict F.next U V) (u : U.layer.X (bd i j)) :
    V.layer.X (bd (F.val a i) (F.val a j)) := (head p).val (bd i j) u

variable (u : U.layer.X (bd i j))

theorem image_vertex :
    ((e.action (bd i j)).val (theta n).pt).app (vertex U u) = vertex V (image p u) := by
  let b : Recognition.LabelSquare p U.label V.label := ⟨e.action,e.natural⟩
  exact b.cells _ u

theorem image_constant (Y : Pre (theta n)) :
    (fixed Y (X := H U i j) (vertex U u)).thenMap (e.action (bd i j)) =
      fixed Y (X := H V (F.val a i) (F.val a j)) (vertex V (image p u)) :=
  (fixed_post Y (X := H U i j) (vertex U u) (e.action (bd i j))).trans
    (congrArg (fixed Y (X := H V (F.val a i) (F.val a j))) (image_vertex e u))

include e r s
theorem image_equivalent (v : U.layer.X (bd i j))
    (b : equivalent U (bd i j) u v) :
    equivalent V (bd (F.val a i) (F.val a j)) (image p u) (image p v) := by
  apply (classes s _ _ _).mp
  change (spaceAt V _ _).cls (vertex V (image p u)) = (spaceAt V _ _).cls (vertex V (image p v))
  erw [← image_vertex e u,← image_vertex e v]
  exact congrArg ((e.action (bd i j)).val (theta n).pt).components ((classes r _ _ _).mpr b)

theorem image_idempotent (h : d < w) (z : U.layer.X (bd x x))
    (b : Idempotent (U := U) h z) :
    Idempotent (U := V) (x := F.val a x) h (image p z) := by
  have v := image_equivalent r e s (U.layer.op (high h x x x) z z) z b
  unfold image at v
  rw [(head p).mult] at v
  exact v

end
end WeakUnits.Cells.Native.Tower.Tensor.Coherent
