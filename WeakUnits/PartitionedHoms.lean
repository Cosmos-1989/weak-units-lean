module
public import WeakUnits.PartitionEndpoints

@[expose] public section

/-! # Disjoint diagram partitions descend along every pair of parallel boundaries -/
namespace WeakUnits.Cells.Native.Union
open Tower (Strict)
noncomputable section
variable {I B : Type} {d w n : Nat} {C : I → Type}
    {S : ∀ i, Signature (C i) d w} {T : Signature B d w}
    {f : ∀ i, FaceMap (S i) T} {A : ∀ i, Layer (S i)}
open Theta Theta.Site Theta.Strings Theta.Collapse.Wreath Theta.Positive
variable {s : Separated f}
variable {U : ∀ i, Tower w (A i).next n} {V : Tower w (layer s A).next n}
    {j : ∀ i, Strict (node s A i) (U i) V}
open Recognition (LabelSquare Covers)
open Pasting (Partition)
open Outer (CompleteSegal ob)
open Labels (point room)
open Labels.Joint (individual Dense)
open Rect.Multi (Top)
variable {h : d < w} {X : ∀ i, C i → Pre (theta (n+1))} {Y : B → Pre (theta (n+1))}
    {q : ∀ i, Recognition.Family (.step h (A i) (U i)) (X i)}
    {p : Recognition.Family (.step h (layer s A) V) Y}
    {g : ∀ i, LabelSquare (.step (put s A i) (j i)) (q i) p}

theorem next (k : Pieces g) :
    Pieces (j := j) (p := individual p) (q := fun i => individual (q i)) (fun i => (g i).next) := by
  intro t
  constructor
  · intro m b y
    obtain ⟨i,a,e⟩ := endpoint_origin k b (t := t) (m := m) y
    subst b
    obtain ⟨x,r⟩ := Decomposes.hom_onto k (i := ⟨i,a.wall⟩)
      ((g i).points a.src) ((g i).points a.tgt) t m y
    exact ⟨⟨i,a⟩,x,congrArg (Sigma.mk _) r⟩
  · intro m a b x y e
    exact origin_injective s A (a₁ := a) (a₂ := b) (Sigma.mk.inj e).1
  · rintro ⟨i,a⟩ m
    exact Decomposes.hom_injective k (i := ⟨i,a.wall⟩)
      ((g i).points a.src) ((g i).points a.tgt) t m

end
end WeakUnits.Cells.Native.Union
