module
public import WeakUnits.ArmTrimming

@[expose] public section

/-! # Occurrence bijections induced by renaming without identifications -/

namespace WeakUnits.Cells.Plane.Paths.Arms
open Native Band Panel
variable {O : Type} {U : Layer (objects O).next} {D : Widths U}
    {G K : U.Ends → Type} {x y z u v w : Tile G}
    {α β γ δ : Sigma G} {i j k : Nat} {l m n : List (Sigma G)}
noncomputable section

namespace Rename
variable (f : ∀ w, G w → K w)

abbrev act := (Subst.rename f).act
abbrev send (a : Sigma G) : Sigma K := ⟨a.1,f a.1 a.2⟩

theorem occurs {c : Sigma K} :
    Present (act f x) c ↔ ∃ a, Present x a ∧ send f a = c := by
  refine Tile.induction (F := fun x =>
    Present (act f x) c ↔ ∃ a, Present x a ∧ send f a = c) ?_ ?_ ?_ x
  · intro w g
    change Present (Tile.symbol (f w g)) c ↔ _
    constructor
    · intro e
      exact ⟨⟨w,g⟩,Present.singleton _,e.of_singleton.symm⟩
    rintro ⟨a,u,rfl⟩
    have k := u.of_singleton
    subst a
    exact Present.singleton ⟨w,f w g⟩
  all_goals
    intro x y z p hx hy
    rw [present_sum ((Subst.rename f).products p),hx,hy]
    constructor
    · rintro (⟨a,u,rfl⟩|⟨a,u,rfl⟩)
      · exact ⟨a,u.up (.left p),rfl⟩
      exact ⟨a,u.up (.right p),rfl⟩
    rintro ⟨a,u,rfl⟩
    exact ((present_sum p).mp u).imp (fun v => ⟨a,v,rfl⟩) (fun v => ⟨a,v,rfl⟩)

theorem here (e : Present x α) : Present (act f x) (send f α) := (occurs f).mpr ⟨α,e,rfl⟩

theorem injective (s : Simple (act f x)) (a : Present x α) (b : Present x β)
    (k : send f α = send f β) : α = β := by
  revert s a b
  refine Tile.induction (F := fun x => Simple (act f x) → Present x α → Present x β → α = β)
    (fun _ _ l r => l.of_singleton.trans r.of_singleton.symm) ?_ ?_ x
  all_goals
    intro x y z p hx hy s a b
    have q := (Subst.rename f).products p
    rcases (present_sum p).mp a with a|a <;> rcases (present_sum p).mp b with b|b
    · exact hx (s.subword (.left q)) a b
    · exact (s.disjoint q (k ▸ here f a) (here f b)).elim
    · exact (s.disjoint q (here f b) (k ▸ here f a)).elim
    exact hy (s.subword (.right q)) a b

theorem weights (W : Weight K) (x : Tile G) :
    W.count (act f x) = (Weight.mk (G := G) (fun {w} a => W.onGen (f w a))).count x := by
  let T : Weight G := ⟨fun {w} a => W.onGen (f w a)⟩
  refine Tile.induction (F := fun x => W.count (act f x) = T.count x) (fun _ => rfl) ?_ ?_ x
  all_goals
    intro x y z p a b
    rw [W.add ((Subst.rename f).products p),T.add p,a,b]

theorem simple (s : Simple (act f x)) : Simple x := by
  intro a
  have h := s (send f a)
  rw [weights] at h
  refine Nat.le_trans (compare _ _ ?_) h
  intro b _
  rw [mark_single]
  split
  · subst b; exact Nat.le_of_eq (mark_self (send f a)).symm
  exact Nat.zero_le _

end Rename
end
end WeakUnits.Cells.Plane.Paths.Arms
