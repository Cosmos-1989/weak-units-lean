module
public import WeakUnits.PartitionedHoms

@[expose] public section

/-! # Top truncation and the full recursive labelling criterion for disjoint components -/
namespace WeakUnits.Cells.Native.Union
open Tower (Strict)
noncomputable section
variable {I B : Type} {d w n : Nat} {C : I → Type}
    {S : ∀ i, Signature (C i) d w} {T : Signature B d w}
    {f : ∀ i, FaceMap (S i) T} {A : ∀ i, Layer (S i)}
open Theta Theta.Site Theta.Strings Theta.Collapse.Wreath Theta.Positive
variable {s : Separated f}
variable {U : ∀ i, Tower w (S i) n} {V : Tower w T n} {j : ∀ i, Strict (f i) (U i) V}
open Tower.Coord (head)
open Recognition (Family LabelSquare Covers names)
open Pasting (Partition)
open Outer (CompleteSegal)
open Rect.Multi (Top)
variable {X : ∀ i, C i → Pre (theta n)} {Y : B → Pre (theta n)}
    {q : ∀ i, Recognition.Family (U i) (X i)} {p : Recognition.Family V Y}
    {g : ∀ i, LabelSquare (j i) (q i) p}
open Labels.Joint (individual Dense)

theorem Forms.coverage (c : Forms s U V j) (r : ∀ i a, CompleteSegal (X i a))
    (t : ∀ i a, Top (X i a)) (l : ∀ i, Covers (U i) (q i))
    (v : ∀ b, CompleteSegal (Y b)) (k : Pieces g) :
    (∀ b, Top (Y b)) ∧ Covers V p := by
  induction c with
  | last s A => exact ⟨pieces_top_zero k t,ground k l⟩
  | @step d n C B S T f s A U V j h e ih =>
    have a := dense k (fun i => (l i).1)
    have b := ih (q := fun i => individual (q i)) (p := individual p)
      (fun i => Recognition.hom_complete (q i) (r i))
      (fun i z => (t i z.wall).homs (r i _) _ _)
      (fun i => (l i).2) (Recognition.hom_complete p v) (next k)
    refine ⟨fun x => Top.of_dense (v x) (Labels.point (p x)) (a x) ?_,a,b.2⟩
    exact fun y z => b.1 (bd y z)

theorem Forms.recognize (c : Forms s U V j) (r : ∀ i a, CompleteSegal (X i a))
    (t : ∀ i a, Top (X i a)) (l : ∀ i, Covers (U i) (q i))
    (v : ∀ b, CompleteSegal (Y b)) (k : Pieces g) : Recognition.Recognized V p :=
  let z := c.coverage r t l v k
  Recognition.recognize v z.1 z.2

end
end WeakUnits.Cells.Native.Union
