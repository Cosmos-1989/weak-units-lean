module
public import WeakUnits.FeedingPaths

@[expose] public section

/-! # Testing additive weights at the occurrences of a labelled word -/

namespace WeakUnits.Cells.Plane.Paths.Arms
open Native Band Panel
variable {O : Type} {U : Layer (objects O).next} {D : Widths U}
    {G K : U.Ends → Type} {x y z u v w : Tile G}
    {α β γ δ : Sigma G} {i j k : Nat} {l m n : List (Sigma G)}
noncomputable section

theorem compare (W T : Weight G) (h : ∀ a : Sigma G, Present x a → W.onGen a.2 ≤ T.onGen a.2) :
    W.count x ≤ T.count x := by
  revert h
  refine Tile.induction (F := fun x => (∀ a : Sigma G, Present x a → W.onGen a.2 ≤ T.onGen a.2) →
    W.count x ≤ T.count x) (fun g p => p ⟨_,g⟩ (Present.singleton _)) ?_ ?_ x
  all_goals
    intro x y z p f g e
    rw [W.add p,T.add p]
    exact Nat.add_le_add (f fun a t => e a (t.up (.left p)))
      (g fun a t => e a (t.up (.right p)))

theorem congruent (W T : Weight G) (h : ∀ a : Sigma G, Present x a → W.onGen a.2 = T.onGen a.2) :
    W.count x = T.count x :=
  Nat.le_antisymm (compare W T fun a w => Nat.le_of_eq (h a w))
    (compare T W fun a w => Nat.le_of_eq (h a w).symm)

theorem counted (W : Weight G) (p : Present x α) (h : 0 < W.onGen α.2) :
    0 < W.count x := by
  refine Nat.lt_of_lt_of_le p (compare (mark α) W ?_)
  intro a _
  rw [mark_single]
  split
  · subst a; exact h
  exact Nat.zero_le _

theorem conserve (W : Weight G) (p : Subword x y) (e : W.count x = W.count y)
    (b : 0 < W.onGen α.2) (h : Present y α) : Present x α := by
  induction p with
  | refl => exact h
  | left t =>
    rw [W.add t] at e
    exact ((present_sum t).mp h).resolve_right (fun v => by have := counted W v b; omega)
  | right t =>
    rw [W.add t] at e
    exact ((present_sum t).mp h).resolve_left (fun v => by have := counted W v b; omega)
  | trans p q i j =>
    have := p.nonincrease W
    have := q.nonincrease W
    exact i (by omega) (j (by omega) h)
  | pair t r p q i j =>
    have := p.nonincrease W
    have := q.nonincrease W
    rw [W.add t,W.add r] at e
    exact (present_sum t).mpr (((present_sum r).mp h).imp (i (by omega)) (j (by omega)))

theorem retains (p : Subword x y) (e : number D x = number D y)
    (b : branch D α) (h : Present y α) : Present x α :=
  conserve (branches D G) p e (Nat.lt_of_lt_of_eq Nat.zero_lt_one b.symm) h

end
end WeakUnits.Cells.Plane.Paths.Arms
