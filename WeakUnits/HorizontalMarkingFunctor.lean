module
public import WeakUnits.RowModelHorizontal

@[expose] public section

/-! # Horizontal restriction of marked positive transformations to the inner markings -/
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
def inner (A : Marking (globes (n+1)) P) (m : Nat) :
    Marking (globes n) (horizontal P m) where
  has k x := ∀ i : Fin m, A.has (Fin.succ (n := n) k)
    ((Boundary.atColumn P (block m ((globes n).upper k)) i).app (m := 0) x)

def pull (f : Marking.Hom A B) (m : Nat) : Marking.Hom (inner A m) (inner B m) where
  map := f.map.pull (along n m)
  keep := by
    intro i v h j
    have e := f.map.natural (n := 0)
      (Strings.column (block m ((globes n).upper i)) j)
      (Boundary.column_mem (site n) (block m ((globes n).upper i)) j) v
    exact (congrArg (fun t => B.has (Fin.succ (n := n) i) t) e).mp
      (f.keep (Fin.succ (n := n) i) _ (h j))

theorem pull_id (A : Marking (globes (n+1)) P) (m : Nat) :
    pull (Marking.Hom.unit A) m = Marking.Hom.unit (inner A m) := rfl

theorem pull_comp (u : Marking.Hom A B) (v : Marking.Hom B C) (m : Nat) :
    pull (u.seq v) m = (pull u m).seq (pull v m) := rfl

abbrev marks (X : Model (n+1)) (m : Nat) := inner (Decoding.weakUnits X) m

def diagram (X : Model (n+1)) (m : Nat) : ModelFor (marks X m) := by
  obtain ⟨V,r⟩ := X
  cases V with
  | step j L V => exact Rows.horizontalModel r (by omega) PUnit.unit m

def face (X : Model (n+1)) (u : Face l m) : Marking.Hom (marks X m) (marks X l) := by
  obtain ⟨V,r⟩ := X
  cases V with
  | step j L V => exact Rows.onSlice r PUnit.unit u

end
end WeakUnits.Cells.Native.ModelFor.Horizontal
