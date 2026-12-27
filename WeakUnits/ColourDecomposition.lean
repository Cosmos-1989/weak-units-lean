module
public import WeakUnits.InitialColourBand

@[expose] public section

/-! # A nonconstant colouring invariant under incidence forces a horizontal seam -/

namespace WeakUnits.Cells.Plane.Paths.Arms
open Native Band Panel
variable {O : Type} {U : Layer (objects O).next} {D : Widths U}
    {G K : U.Ends → Type} {x y z u v w : Tile G}
    {α β γ δ : Sigma G} {i j k : Nat} {l m n : List (Sigma G)}
noncomputable section

namespace Colour
variable {χ : Sigma G → Prop} {r s : Prop}

theorem horizontal_band (p : H x y z) (a : Begins D χ x) (b : Begins D χ y) :
    Begins D χ z := by
  obtain ⟨u,r,h⟩ := a
  obtain ⟨v,s,k⟩ := b
  rcases h.cut with rfl|⟨t,l,g,f,n⟩
  · by_cases e : r = s
    · subst s
      rcases k.cut with rfl|⟨t,l,g,f,n⟩
      · exact ⟨_,_,h.solid.join k.solid p,.inl rfl⟩
      obtain ⟨w,j,d⟩ := h_reverse g p
      exact ⟨_,_,h.solid.join k.solid j,.inr ⟨_,_,d,f,n⟩⟩
    exact ⟨_,_,h.solid,.inr ⟨_,_,p,k.first_wire,e⟩⟩
  obtain ⟨w,j,d⟩ := h_assoc g p
  exact ⟨_,_,h.solid,.inr ⟨_,_,d,First.across j f,n⟩⟩

theorem vertical_band (p : Vt x y z) (c : Fixed D z χ)
    (a : Begins D χ x) (b : Begins D χ y) : Begins D χ z := by
  obtain ⟨u,r,h⟩ := a
  obtain ⟨v,s,k⟩ := b
  have e := match_at p c h.first_wire k.first_wire
  subst s
  have same := Band.matching p c h k
  rcases h.cut with rfl|⟨a,t,g,f,n⟩ <;> rcases k.cut with rfl|⟨b,s,j,l,m⟩
  · exact ⟨_,_,h.solid.join k.solid p,.inl rfl⟩
  · rw [p.vertical.2.1] at same
    exact (Nat.ne_of_lt (D.short_left j.horizontal.1) same.symm).elim
  · rw [← p.vertical.2.1] at same
    exact (Nat.ne_of_lt (D.short_left g.horizontal.2) same).elim
  have cuts := D.cut (p.vertical.2.1 ▸ g.horizontal.2 : H u.tgt a.tgt y.src) j.horizontal.1 same
  obtain ⟨_,_,i,q,d⟩ := square_back g j p cuts.1 cuts.2
  exact ⟨_,_,h.solid.join k.solid i,.inr ⟨_,_,d,First.down q f,n⟩⟩

theorem begins (p : Fixed D x χ) : Begins D χ x := by
  revert p
  refine Tile.induction (F := fun x => Fixed D x χ → Begins D χ x) ?_ ?_ ?_ x
  · intro w g _
    refine ⟨Tile.symbol g,χ ⟨w,g⟩,?_,.inl rfl⟩
    exact fun _ h => congrArg χ h.of_singleton
  · intro x y z p l r h
    exact horizontal_band p (l (h.restrict (.left p))) (r (h.restrict (.right p)))
  intro x y z p l r h
  exact vertical_band p h (l (h.restrict (.left p))) (r (h.restrict (.right p)))

theorem constant (p : Fixed D x χ) (h : Seamless x) (a : Present x α) (b : Present x β) :
    χ α = χ β := by
  obtain ⟨u,r,f⟩ := begins p
  rcases f.cut with rfl|⟨_,_,q,_⟩
  · exact (f.solid a).trans (f.solid b).symm
  exact (h q).elim

end Colour
end
end WeakUnits.Cells.Plane.Paths.Arms
