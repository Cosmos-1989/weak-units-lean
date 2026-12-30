module
public import WeakUnits.DisjointMaps

@[expose] public section

/-! # Existence and uniqueness of strict maps out of a disjoint union -/
namespace WeakUnits.Cells.Native.Union
open Tower (Strict)
noncomputable section
variable {I B : Type} {d w n : Nat} {C : I → Type}
    {S : ∀ i, Signature (C i) d w} {T : Signature B d w}
    {f : ∀ i, FaceMap (S i) T} {A : ∀ i, Layer (S i)}
variable {D : Type} {R : Signature D d w} {g : FaceMap T R} {L : Layer R}
    {s : Separated f}
variable {U : ∀ i, Tower w (S i) n} {V : Tower w T n} {j : ∀ i, Strict (f i) (U i) V}
    {W : Tower w R n}
open Tower.Coord (head)

theorem Forms.descend (c : Forms s U V j) (p : ∀ i, Strict ((f i).seq g) (U i) W) :
    ∃ a : Strict g V W, ∀ i, (j i).seq a = p i := by
  induction c generalizing D with
  | last s A =>
    cases W with
    | last L =>
      refine ⟨.last (merge s (fun i => head (p i))),fun i => ?_⟩
      exact asLast (p i)
  | @step d n C B S T f s A U V j h e ih =>
    cases W with
    | step _ L W =>
      let a : Step g (layer s A) L := merge s (fun i => head (p i))
      obtain ⟨u,hu⟩ := ih (g := a.next) (W := W) (fun i => rest (p i))
      refine ⟨.step a u,fun i => ?_⟩
      exact (congrArg (Strict.step ((put s A i).seq a)) (hu i)).trans (asStep (p i))

theorem Forms.ext (c : Forms s U V j) (p q : Strict g V W)
    (e : ∀ i, (j i).seq p = (j i).seq q) : p = q := by
  induction c generalizing D with
  | last s A =>
    cases p with | last p =>
      cases q with | last q =>
        exact congrArg Strict.last (unique (fun i => congrArg head (e i)))
  | @step d n C B S T f s A U V j h z ih =>
    cases p with | step p r =>
      cases q with | step q t =>
        have k : p = q := unique (fun i => congrArg head (e i))
        subst q
        refine congrArg (Strict.step p) (ih (g := p.next) r t ?_)
        intro i
        have hi : Strict.step ((put s A i).seq p) ((j i).seq r) =
            Strict.step ((put s A i).seq p) ((j i).seq t) := e i
        exact eq_of_heq (Strict.step.inj hi).2

end
end WeakUnits.Cells.Native.Union
