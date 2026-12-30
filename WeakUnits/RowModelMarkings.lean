module
public import WeakUnits.RowModelCoordinates
public import WeakUnits.DecodingStrings

@[expose] public section

/-! # Column marks in the outer diagram agree exactly with higher markings at the original globes -/
namespace WeakUnits.Cells.Native.ModelFor.Rows
open Theta Theta.Site Theta.Positive
open Rect (block uniform)
open Rect.Prolong.Tables (entry flags MarkedTable Names Face sub)
open Row (ord horizontal)
open Labels.Arrays (pairAt names pack Content table factor reduce_inner admissible)
open Disks (globes)
noncomputable section
variable {B : Type} {n d w l m : Nat} {S : Signature B d w} {L : Layer S}
    {V : Tower w L.next n} {j : d < w} (r : (Tower.step j L V).Recursive)
    (b : d+1+n ≤ w) (a : B) {s t : (theta n).Obj}
abbrev outer (j : d < w) (V : Tower w L.next n) (a : B) (m : Nat) :=
  horizontal ((Tower.step j L V).nerve a) m

def columns (j : d < w) (V : Tower w L.next n) (a : B) (m : Nat) :
    Marking (globes n) (outer j V a m) where
  has k x := ∀ i : Fin m, ((Tower.step j L V).marks a).has (Fin.succ (n := n) k)
    ((Boundary.atColumn ((Tower.step j L V).nerve a) (block m ((globes n).upper k)) i).app
      (m := 0) x)

theorem column_test (j : d < w) (k : Fin n) (x : strings V a m ((globes n).upper k)) :
    (columns j V a m).has k x ↔ (marks V.marks (pairAt L a) m).has k (coordinates a x) := by
  apply forall_congr'
  intro i
  exact iff_of_eq (congrArg (fun y => ((Tower.step j L V).marks a).has (Fin.succ k) y)
    (Decoding.column_value j x i))

def split (j : d < w) (V : Tower w L.next n) (a : B) (m : Nat) :
    Marking.Hom (columns j V a m) (marks V.marks (pairAt L a) m) where
  map := {
    val := fun t => ⟨fun x => coordinates a (V := V) (t := t) (m := m) x,fun _ _ => rfl⟩
    natural := by
      intro s t d g h x
      let u : strings V a m t := x
      exact congrArg (Sigma.mk (names u))
        (funext (reduce_inner j g h (names u) (N := V.system) u.cell)) }
  keep k x := (column_test (V := V) a (m := m) j k x).mp

def join (j : d < w) (V : Tower w L.next n) (a : B) (m : Nat) :
    Marking.Hom (marks V.marks (pairAt L a) m) (columns j V a m) where
  map := {
    val := fun t => ⟨fun x => stringOf a (V := V) (t := t) (m := m) x,fun _ _ => rfl⟩
    natural := by
      intro s t d g h x
      exact congrArg (stringOf a (V := V) (m := m) (t := s))
        ((split j V a m).map.natural (n := d) g h (stringOf a (V := V) (m := m) (t := t) x)).symm }
  keep k x := (column_test (V := V) a (m := m) j k (stringOf a (t := _) (V := V) (m := m) x)).mpr

end
end WeakUnits.Cells.Native.ModelFor.Rows
