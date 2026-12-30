module
public import WeakUnits.PartitionedLabels

@[expose] public section

/-! # Bijections of top-dimensional cell classes in a partition -/
namespace WeakUnits.Cells.Native.Union
open Tower (Strict)
noncomputable section
variable {I B : Type} {d w n : Nat} {C : I → Type}
    {S : ∀ i, Signature (C i) d w} {T : Signature B d w}
    {f : ∀ i, FaceMap (S i) T} {A : ∀ i, Layer (S i)}
open Theta Theta.Site Theta.Strings Theta.Collapse.Wreath Theta.Positive
variable {s : Separated f}

open Recognition (LabelSquare Covers names Bijective)
open Pasting (Partition)
open Outer (CompleteSegal)
open Rect.Multi (Top)
variable {X : ∀ i, C i → Pre (theta 0)} {Y : B → Pre (theta 0)}
    {q : ∀ i, Recognition.Family (.last (A i)) (X i)}
    {p : Recognition.Family (.last (layer s A)) Y}
    {g : ∀ i, LabelSquare (.last (put s A i)) (q i) p}
theorem value (g : ∀ i, LabelSquare (.last (put s A i)) (q i) p)
    (i : I) (a : C i) (x : (A i).X a) :
    (((g i).app a).val ()).components (names (q i) a x) =
      names p ((f i).map a) (At.put i a x) :=
  congrArg ((Y ((f i).map a)).obj ()).cls ((g i).cells a x)

theorem unique_name (k : Pieces g) (l : ∀ i, Bijective (q i))
    {a b} (x : At f A a) (y : At f A b)
    (e : (⟨a,names p a x⟩ : Σ c, ((Y c).obj ()).components) = ⟨b,names p b y⟩) :
    HEq x y := by
  cases x with | put i a x =>
    cases y with | put j b y =>
      rw [← value g i a x,← value g j b y] at e
      have h : (⟨i,a⟩ : Σ i, C i) = ⟨j,b⟩ :=
        (k ()).same_component (i := ⟨i,a⟩) (l := ⟨j,b⟩)
          (x := (((q i) a).val ()).app (m := 0) x) (y := (((q j) b).val ()).app (m := 0) y) e
      cases h
      have d := (k ()).injective ⟨i,a⟩ (a₁ := names (q i) a x) (a₂ := names (q i) a y)
        (eq_of_heq (Sigma.mk.inj e).2)
      exact heq_of_eq (congrArg (At.put i a) ((l i a).1 d))

theorem ground (k : Pieces g) (l : ∀ i, Bijective (q i)) : Bijective p := by
  intro b
  constructor
  · intro x y e
    exact eq_of_heq (unique_name k l x y (congrArg (Sigma.mk b) e))
  · intro v
    induction v using Quotient.inductionOn with
    | _ z =>
      obtain ⟨i,a,y,h⟩ := labels_hit k b z
      cases h
      obtain ⟨x,d⟩ := (l i a).2 (((X i a).obj ()).cls y)
      exact ⟨At.put i a x,(value g i a x).symm.trans (congrArg (((g i).app a).val ()).components d)⟩

end
end WeakUnits.Cells.Native.Union
