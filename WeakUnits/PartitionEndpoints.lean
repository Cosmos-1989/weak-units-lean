module
public import WeakUnits.PartitionNames

@[expose] public section

/-! # Matching endpoint tags and essential surjectivity of componentwise labels -/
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

theorem dense (k : Pieces g) (l : ∀ i, Dense (q i)) : Dense p := by
  intro b z
  obtain ⟨i,a,y,e⟩ := labels_hit k b z
  cases e
  obtain ⟨x,c⟩ := l i a y
  exact ⟨At.put i a x,(congrArg ((Y _).obj (theta (n+1)).pt).cls
    ((g i).points x).symm).trans (congrArg (((g i).app a).val (theta (n+1)).pt).components c)⟩

theorem vertex_index (k : Pieces g) {b} (x : At f A b) (m : Nat) :
    (k (theta (n+1)).pt).idx (b := b)
      ((ob (Y b)).constant (point (p b) x) m) = tag x := by
  cases x with
  | put i a x =>
    have t := Decomposes.constant ((g i).points x) m
    erw [← t]
    exact (k (theta (n+1)).pt).applied ⟨i,a⟩ _

theorem endpoint_tags (k : Pieces g) (b : (layer s A).Ends) {t : (theta n).Obj} {m}
    (z : ((room b (p b.wall)).obj t).obj m) :
    tag (A := A) (f := f) b.src = tag (A := A) (f := f) b.tgt := by
  erw [← vertex_index k (b := b.wall) b.src m,← vertex_index k (b := b.wall) b.tgt m,
    ← z.property.1,← z.property.2]
  exact (k.locate (Strings.source t) z.val).trans (k.locate (Strings.target t) z.val).symm

theorem endpoint_origin (k : Pieces g) (b : (layer s A).Ends) {t : (theta n).Obj} {m}
    (z : ((room b (p b.wall)).obj t).obj m) :
    ∃ i, ∃ a, (node s A i).map a = b := by
  have e := endpoint_tags k b z
  clear z
  cases b with
  | mk b x y =>
    change At f A b at x y
    cases x with
    | put i a x =>
      obtain ⟨v,d⟩ := put_of_tag (i := i) (a := a) (A := A) (f := f) y e.symm
      subst y
      exact ⟨i,⟨a,x,v⟩,rfl⟩

end
end WeakUnits.Cells.Native.Union
