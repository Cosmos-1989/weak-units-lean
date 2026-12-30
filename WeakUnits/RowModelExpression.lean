module
public import WeakUnits.RowModelInterchange

@[expose] public section

/-! # The functorial row and its expression as a coproduct of products have identical face maps -/
namespace WeakUnits.Cells.Native.ModelFor.Horizontal
open Theta Theta.Site Theta.Positive
open Cells.Native.Globular (Model Arrow)
open Disks (globes)
open Rect (block uniform)
open Rect.Prolong.Tables (Face)
open Row (ord along horizontal)
open Labels.Arrays (admissible)
noncomputable section
variable {n l m k : Nat} {P Q R : Space (site (n+1))}
    {A : Marking (globes (n+1)) P} {B : Marking (globes (n+1)) Q}
    {C : Marking (globes (n+1)) R} {X Y Z : Model (n+1)}
theorem unique {E H : Space (site n)} {M : Marking (globes n) E} {N : Marking (globes n) H}
    (V : ModelFor M) (W : ModelFor N) (f : Marking.Hom M N) (p : Arrow V.obj W.obj)
    (e : (Decoding.marked p).seq W.encode = V.encode.seq f) : map V W f = p := by
  apply read_inj V W
  rw [read_map]
  unfold read
  rw [e]
  exact (congrArg (fun u : Marking.Hom M M => u.seq f) V.right).symm

section
variable {L : Layer (initial (n+1))} {V : Tower (n+1) L.next n} {j : 0 < n+1}
    (r : (Tower.step j L V).Recursive)
abbrev root (r : (Tower.step j L V).Recursive) : Model (n+1) := ⟨_,r⟩

theorem root_level (m : Nat) : atLevel (root r) m =
    (Rows.level r (by omega) PUnit.unit m).obj := rfl

theorem root_face (u : Face l m) : alongFace (root r) u =
    Rows.face (Rows.faces r PUnit.unit) (Rows.lower r (by omega)) u :=
  unique (diagram (root r) m) (diagram (root r) l) _ _ (Rows.commute r (by omega) PUnit.unit u)
end

end
end WeakUnits.Cells.Native.ModelFor.Horizontal
