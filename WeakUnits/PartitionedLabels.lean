module
public import WeakUnits.PartitionHomFibres
public import WeakUnits.PositiveNerveSums

@[expose] public section

/-! # Decompositions of a label into a family of labelled components -/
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
abbrev flatten (f : ∀ i, FaceMap (S i) T) : (Σ i, C i) → B :=
  fun u => (f u.1).map u.2

abbrev Pieces (g : ∀ i, LabelSquare (j i) (q i) p) :=
  Decomposes (Y := Y) (E := fun u : Σ i, C i => X u.1 u.2) (flatten f)
    (fun u => (g u.1).app u.2)

theorem pieces_top_zero {X : ∀ i, C i → Pre (theta 0)} {Y : B → Pre (theta 0)}
    {U : ∀ i, Tower w (S i) 0} {V : Tower w T 0} {j : ∀ i, Strict (f i) (U i) V}
    {q : ∀ i, Recognition.Family (U i) (X i)} {p : Recognition.Family V Y}
    {g : ∀ i, LabelSquare (j i) (q i) p}
    (k : Pieces g) (l : ∀ i a, Top (n := 0) (X i a)) (b : B) : Top (n := 0) (Y b) :=
  (k ()).truncated (fun i => l i.1 i.2) b

theorem labels_hit (k : Pieces g) (b : B) (z : ((Y b).obj (theta n).pt).obj 0) :
    ∃ i a, ∃ x : ((X i a).obj (theta n).pt).obj 0,
      (⟨(f i).map a,(((g i).app a).val (theta n).pt).app x⟩ :
        Σ b, ((Y b).obj (theta n).pt).obj 0) = ⟨b,z⟩ := by
  obtain ⟨⟨i,a⟩,x,e⟩ := (k (theta n).pt).cover z
  exact ⟨i,a,x,e⟩

end
end WeakUnits.Cells.Native.Union
