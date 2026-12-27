module
public import WeakUnits.BoxExpansions

@[expose] public section

/-! # Expansion and recovery of full routes with the same boundary ports -/

namespace WeakUnits.Cells.Plane.Paths.Arms
open Native Band Panel Ribbon PathCode Ribbon.Adjoin Wiring.Address
open Theta.Positive.PureSite Native.FreeSource Native.Diagram
variable {O : Type} {E : (objects O).Ends → Type} {G : (paths E).Ends → Type}
    {x y z : Tile G} {α β γ δ : Sigma G} {i j k M : Nat}
    {p q : Alphabet.Word (two G)}
noncomputable section

namespace Padding
variable {R : Amount G} {u v w : Tile (Adjoin G)} {e : Sigma E}
    {a b c : Sigma (Adjoin G)} {d f : Bool} {h m n : Nat} {q : Piece (paths E)}

variable {l l' r r' : List (Sigma G)} {a₁ a₂ b₁ b₂ t t' : List (Sigma (Adjoin G))}

theorem expand (R : Amount G) (p : travel (widths E) x i j l) :
    ∃ t, travel (widths E) ((pad R).act x) i j t ∧ Expands R l t := by
  revert i j l
  refine Tile.induction (F := fun x => ∀ {i j l}, travel (widths E) x i j l →
    ∃ t, travel (widths E) ((pad R).act x) i j t ∧ Expands R l t) ?_ ?_ ?_ x
  · intro w g i j l h
    rw [single] at h
    obtain ⟨a,b,rfl⟩ := h
    exact route_exists R ⟨w,g⟩ a b
  · intro x y z p hx hy i j l h
    rw [horizontal _ p] at h
    rw [horizontal _ ((pad R).products p)]
    rcases h with h|⟨u,v,rfl,rfl,h⟩
    · obtain ⟨a,b,c⟩ := hx h
      exact ⟨a,.inl b,c⟩
    obtain ⟨a,b,c⟩ := hy h
    exact ⟨a,.inr ⟨u,v,rfl,rfl,b⟩,c⟩
  intro x y z p hx hy i j l h
  rw [vertical _ p] at h
  rw [vertical _ ((pad R).products p)]
  obtain ⟨k,a,b,f,g,rfl⟩ := h
  obtain ⟨u,t,v⟩ := hx f
  obtain ⟨m,q,w⟩ := hy g
  exact ⟨u ++ m,⟨_,_,_,t,q,rfl⟩,v.append w⟩

theorem recover (h : travel (widths E) ((pad R).act x) i j t) :
    ∃ l, travel (widths E) x i j l ∧ Expands R l t := by
  revert i j t
  refine Tile.induction (F := fun x => ∀ {i j t}, travel (widths E) ((pad R).act x) i j t →
    ∃ l, travel (widths E) x i j l ∧ Expands R l t) ?_ ?_ ?_ x
  · intro w g i j l h
    have b := bound (widths E) _ h
    exact ⟨[⟨w,g⟩],⟨b.1,b.2,rfl⟩,at_letter (made R _) ⟨_,_,h⟩⟩
  · intro x y z p hx hy i j l h
    rw [horizontal _ ((pad R).products p)] at h
    rw [horizontal _ p]
    rcases h with h|⟨u,v,rfl,rfl,h⟩
    · obtain ⟨a,b,c⟩ := hx h
      exact ⟨a,.inl b,c⟩
    obtain ⟨a,b,c⟩ := hy h
    exact ⟨a,.inr ⟨u,v,rfl,rfl,b⟩,c⟩
  intro x y z p hx hy i j l h
  rw [vertical _ ((pad R).products p)] at h
  rw [vertical _ p]
  obtain ⟨k,a,b,f,g,rfl⟩ := h
  obtain ⟨u,t,v⟩ := hx f
  obtain ⟨m,q,w⟩ := hy g
  exact ⟨u ++ m,⟨_,_,_,t,q,rfl⟩,v.append w⟩

theorem ordered (R : Amount G) (h : Earlier (widths E) x α β) :
    Earlier (widths E) ((pad R).act x) (lifted α) (lifted β) := by
  obtain ⟨l,m,n,i,j,g⟩ := h
  obtain ⟨t,p,e⟩ := expand R g
  obtain ⟨a,b,c,d,rfl,_,s,_,_⟩ := e.locate
  have u : lifted β ∈ b :=
    (s.contains _).mpr (List.mem_append.mpr (.inr (List.mem_cons_self ..)))
  exact earlier_right (l := a ++ c) (m := d ++ b) ⟨i,j,p⟩ (List.mem_append.mpr (.inr u))

end Padding
end
end WeakUnits.Cells.Plane.Paths.Arms
