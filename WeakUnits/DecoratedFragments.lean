module
public import WeakUnits.NaturalNames

@[expose] public section

/-! # Restricting a wire decoration to independent intervals of a fragment -/

namespace WeakUnits.Cells.Plane.Paths.Arms
open Native Band Panel
variable {O : Type} {U : Layer (objects O).next} {D : Widths U}
    {G K : U.Ends → Type} {x y z u v w : Tile G}
    {α β γ δ : Sigma G} {i j k : Nat} {l m n : List (Sigma G)}
noncomputable section

open Wiring Wiring.Address
variable {C : Type} {F : Gate D C G K} {f : Subst K G}
    {a b c : Tile K} {r s : List C}

theorem fragment (π : Gate.Projection F f) (p : Subword x y) (h : F.run y r s a) :
    ∃ b, Subword b a ∧ ∃ l m, F.run x l m b := by
  induction p generalizing r s a with
  | refl => exact ⟨_,.refl _,_,_,h⟩
  | left q =>
    cases q with
    | join t u v =>
      rcases Expression.direction t with rfl|rfl
      · rw [F.tensor (.join t u v)] at h
        obtain ⟨l,_,d⟩ := h
        exact ⟨_,.left d,_,_,l⟩
      rw [F.stack (.join t u v)] at h
      obtain ⟨l,_,d⟩ := h
      exact ⟨_,.left d,_,_,l⟩
  | right q =>
    cases q with
    | join t u v =>
      rcases Expression.direction t with rfl|rfl
      · rw [F.tensor (.join t u v)] at h
        obtain ⟨_,m,d⟩ := h
        exact ⟨_,.right d,_,_,m⟩
      rw [F.stack (.join t u v)] at h
      obtain ⟨_,m,d⟩ := h
      exact ⟨_,.right d,_,_,m⟩
  | trans _ _ i j =>
    obtain ⟨_,k,_,_,e⟩ := j h
    obtain ⟨_,l,w⟩ := i e
    exact ⟨_,l.trans k,w⟩
  | pair q t _ _ i j =>
    rw [F.tensor t] at h
    obtain ⟨u,v,k⟩ := h
    obtain ⟨a,l,i₀,o₀,m⟩ := i u
    obtain ⟨b,n,i₁,o₁,o⟩ := j v
    obtain ⟨c,d⟩ := Product.across (x := a) (y := b) (by
      have g := q.horizontal.1.line.2.1
      rw [← π.project m,← π.project o] at g
      exact g)
    refine ⟨_,.pair d k l n,i₀ ++ i₁,o₀ ++ o₁,?_⟩
    rw [F.tensor q]
    exact ⟨m,o,d⟩

theorem to_parts (π : Gate.Projection F f) (p : Subword x y) (h : F.run y r s a) :
    ∃ b, Subword b a ∧ f.act b = x := by
  obtain ⟨b,q,_,_,v⟩ := fragment π p h
  exact ⟨b,q,π.project v⟩

end
end WeakUnits.Cells.Plane.Paths.Arms
