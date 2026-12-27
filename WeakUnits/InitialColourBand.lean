module
public import WeakUnits.PrecedenceColours

@[expose] public section

/-! # Maximal initial monochromatic bands and their changes of colour -/

namespace WeakUnits.Cells.Plane.Paths.Arms
open Native Band Panel
variable {O : Type} {U : Layer (objects O).next} {D : Widths U}
    {G K : U.Ends → Type} {x y z u v w : Tile G}
    {α β γ δ : Sigma G} {i j k : Nat} {l m n : List (Sigma G)}
noncomputable section

namespace Colour
variable {χ : Sigma G → Prop} {r s : Prop}

/-- The first band either occupies the whole word, or the first wire of
its neighbour witnesses a change of colour on both boundaries. -/
structure Band (D : Widths U) (χ : Sigma G → Prop) (x u : Tile G) (r : Prop) : Prop where
  solid : Solid χ u r
  cut : x = u ∨ ∃ v s, H u v x ∧ First D χ v s ∧ r ≠ s

def Begins (D : Widths U) (χ : Sigma G → Prop) (x : Tile G) :=
  ∃ u r, Band D χ x u r

namespace Band

theorem first_wire (h : Band D χ x u r) : First D χ x r := by
  obtain ⟨_,p⟩ := first D u
  have a := h.solid.on_path p
  rcases h.cut with rfl|⟨_,_,k,_⟩
  · exact a
  exact First.across k a

theorem input (h : Band D χ x u r) (k : i < D.len u.src) : ∃ j, At D χ x i j r := by
  obtain ⟨j,l,f⟩ := start D u k
  obtain ⟨m,a,t,w⟩ := h.solid.on_path f
  rcases h.cut with rfl|⟨_,_,p,_⟩
  · exact ⟨j,m,a,t,w⟩
  exact ⟨j,m,a,by rw [horizontal D p]; exact .inl t,w⟩

theorem output (h : Band D χ x u r) (k : j < D.len u.tgt) : ∃ i, At D χ x i j r := by
  obtain ⟨i,l,f⟩ := finish D u k
  obtain ⟨m,a,t,w⟩ := h.solid.on_path f
  rcases h.cut with rfl|⟨_,_,p,_⟩
  · exact ⟨i,m,a,t,w⟩
  exact ⟨i,m,a,by rw [horizontal D p]; exact .inl t,w⟩

theorem change_at (p : H u v x) (a : First D χ v s) :
    At D χ x (D.len u.src) (D.len u.tgt) s := by
  obtain ⟨l,b,f,i⟩ := a
  exact ⟨l,b,by rw [horizontal D p]; exact .inr ⟨0,0,rfl,rfl,f⟩,i⟩

theorem sizes (h : Band D χ x u r) : D.len u.src ≤ D.len x.src ∧ D.len u.tgt ≤ D.len x.tgt := by
  rcases h.cut with rfl|⟨_,_,k,_⟩
  · exact ⟨Nat.le_refl _,Nat.le_refl _⟩
  exact ⟨Nat.le_of_lt (D.short_left k.horizontal.1),Nat.le_of_lt (D.short_left k.horizontal.2)⟩

theorem matching (p : Vt x y z) (c : Fixed D z χ) (h : Band D χ x u r)
    (k : Band D χ y v r) : D.len u.tgt = D.len v.src := by
  apply Nat.le_antisymm
  · apply Nat.le_of_not_gt
    intro e
    obtain ⟨_,t⟩ := h.output e
    rcases k.cut with rfl|⟨_,_,f,g,w⟩
    · exact Nat.not_lt_of_ge h.sizes.2 (p.vertical.2.1.symm ▸ e)
    exact w (match_at p c t (change_at f g))
  apply Nat.le_of_not_gt
  intro e
  obtain ⟨_,t⟩ := k.input e
  rcases h.cut with rfl|⟨_,_,f,g,w⟩
  · exact Nat.not_lt_of_ge k.sizes.1 (p.vertical.2.1 ▸ e)
  exact w (match_at p c (change_at f g) t).symm

end Band

end Colour
end
end WeakUnits.Cells.Plane.Paths.Arms
