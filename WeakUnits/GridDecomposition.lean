module
public import WeakUnits.TaggedSquare

@[expose] public section

/-! # Row decompositions from smaller universal presentations on homs -/
namespace WeakUnits.Cells
open Theta Theta.Site Theta.Strings Theta.Collapse.Wreath Fibres Theta.Positive
variable {B : Type} {n d : Nat} {S : Signature B d} {i j : Fin 4} {a b c : B}
namespace Family
noncomputable section

namespace Mark
open Theta.Positive.Assembly (prod sum fullProd fullSum productMap productMarks)
open Theta.Positive.Row (horizontal along)
open Theta.Positive.Rect (block)
open Pasting (Simp Map Arrow HEquiv)
variable {F : Family S (n+1)} {A : Layer S} (M : Mark F A) (G : Grids M.inside)
    (h : d < 4) {I : Type} (l : I → B) {x y : (theta n).Obj} {k r : Nat}

open Outer (ob arr dom cod one)
open Unital.Change (chosen obj forget atV)
open Disks (globes)
variable {T : B → Pre (theta (n+1))}
    (p : ∀ a, Mor ((M.select G h).diagrams a) (restrict (site (n+1)) (T a)))
    {R H : Shape (theta n)}

variable {Y : A.Ends → Pre (theta n)}
    (q : ∀ b, Mor (G.diagrams b) (restrict (site n) (Y b)))
    (D : ∀ a, Marking (globes (n+1)) ((M.select G h).diagrams a))
    (E : ∀ e, Marking (globes n) (G.diagrams e))
open Theta.Positive.Row (Columns Decomposition)
open Outer (CompleteSegal)

def Raised : Prop :=
  ∀ e (j : Fin n) t, (E e).has j t →
    (D e.wall).has j.succ (M.suspendGrid G h e t)

abbrev jointMarks := productMarks (fun i => D (l i))

abbrev slotMarks (k : Nat) := Assembly.marks
  (fun s : Tags A l k => productMarks (fun w => E (bounds l s w)))

theorem raises (g : M.Raised G h D E) (k : Nat) :
    Theta.Positive.Row.Columns (M.jointMarks G h l D) (M.slotMarks G l E k) (M.combine G h l k) := by
  intro j t a u i
  let w := (i,u)
  have z := g (bounds l t.1 w) j (t.2 w) (a w)
  exact (congrArg ((D (l i)).has j.succ)
    (Subtype.ext (M.column_assembly G h l t.1 t.2 i u))).mpr z

def decompose (b : M.Fibres G h p q) (c : ∀ a, CompleteSegal (T a))
    (g : M.Raised G h D E) (z : Assembly.stable E q) (k : Nat) :
    Decomposition (M.jointMarks G h l D) (M.liftMap G h l p) k :=
  let v : Assembly.succeeds (M.slotMarks G l E k) (Fibres.pairs (q := q) l k) :=
    Assembly.disjoint _ _ (fun s : Tags A l k => z (I × Fin k) (bounds l s))
  { src := sum (M.slots G l (k := k))
    dst := Fibres.target l Y k
    marks := M.slotMarks G l E k
    map := Fibres.pairs (q := q) l k
    left := M.combine G h l k
    right := b.projection l k
    square := b.compatibility l k
    weak := M.combine_weak G h l k
    equiv := fun x => HEquiv.of_trivial (b.trivial l c k x)
    columns := M.raises G h l D E g k
    valid := v.choose
    universal := v.choose_spec }

end Mark
end
end Family
end WeakUnits.Cells
