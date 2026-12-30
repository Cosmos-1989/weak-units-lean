module
public import WeakUnits.RowModelExpression
public import WeakUnits.RepetitionBlocks

@[expose] public section

/-! # Vertices and adjacent edges of an actual horizontal slice -/
namespace WeakUnits.Cells.Native.ModelFor.Spine
open Theta Theta.Site Theta.Strings Theta.Collapse.Wreath Theta.Positive
open Rect (block uniform)
open Rect.Prolong.Tables (Names Face sub)
open Row (ord)
open Labels.Arrays (admissible)
open Unital.Blocks (pick)
open Unital.Extension.Pin (unitStep)
open Disks (globes)
noncomputable section
variable {B : Type} {n d w m : Nat} {S : Signature B d w} {L : Layer S}
    {V : Tower w L.next n} {j : d < w} {a : B} {s t : (theta n).Obj}
open Cells.Native.Globular (Model Arrow)
open ModelFor.Horizontal (face diagram marks)
variable {X : Model (n+1)} {l : Nat}
abbrev Value (X : Model (n+1)) (m : Nat) (t : (theta n).Obj) :=
  (X.val.system.atShape (block m t)).X PUnit.unit

def act (u : Face l m) (x : Value X m t) : Value X l t :=
  ((face X u).map.val t).app (m := 0) x

abbrev vertexAt (i : Fin (m+1)) (x : Value X m t) : Value X 0 t := act (pick i) x
abbrev edgeAt (i : Fin m) (x : Value X m t) : Value X 1 t := act (unitStep i) x

section
variable {A : Layer (initial (n+1))} {W : Tower (n+1) A.next n} {h : 0 < n+1}
    (r : (Tower.step h A W).Recursive)
open ModelFor.Horizontal (root)
open Labels.Arrays (names take_single)

def zero (W : Tower (n+1) A.next n) (t : (theta n).Obj) (p : A.X PUnit.unit) :
    String W.system PUnit.unit (block 0 t) :=
  ⟨fun _ _ => p,fun i => Fin.elim0 i⟩

theorem vertex (i : Fin (m+1)) (x : String W.system PUnit.unit (block m t)) :
    vertexAt (X := root r) (t := t) i x =
      zero W t (x.node i.val (Nat.le_of_lt_succ i.isLt)) :=
  String.ext (fun _ _ => rfl) (fun i => Fin.elim0 i)

theorem edge (i : Fin m) (x : String W.system PUnit.unit (block m t)) :
    edgeAt (X := root r) (t := t) i x = String.bead (N := W.system) (x.cell i) := by
  apply String.ext
  · intro k a
    cases k <;> rfl
  intro l
  obtain rfl : l = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
  exact heq_of_eq (take_single (N := W.system) (t := t) h (names x) i x.cell)

end

end
end WeakUnits.Cells.Native.ModelFor.Spine
