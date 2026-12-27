module
public import WeakUnits.PaddedRoutes

@[expose] public section

/-! # No new predecessor or successor on a protected exterior arm -/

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

theorem before (s : Simple x) (p : Path (widths E) x (l ++ β :: r))
    (h : Earlier (widths E) x α β) (e : α ∈ l ++ β :: r) : α ∈ l := by
  rcases List.mem_append.mp e with t|t
  · exact t
  rcases List.mem_cons.mp t with rfl|v
  · exact (Earlier.irrefl s _ h).elim
  exact (Earlier.irrefl s _ (Earlier.trans s h (earlier_right p v))).elim

theorem after (s : Simple x) (p : Path (widths E) x (l ++ α :: r))
    (h : Earlier (widths E) x α β) (e : β ∈ l ++ α :: r) : β ∈ r := by
  rcases List.mem_append.mp e with t|t
  · exact (Earlier.irrefl s _ (Earlier.trans s h (earlier_left p t))).elim
  rcases List.mem_cons.mp t with rfl|v
  · exact (Earlier.irrefl s _ h).elim
  exact v

theorem front (s : Simple x) (k : R.inlet α = 0)
    (free : ∀ g, Earlier (widths E) x g α → R.inlet g = 0 ∧ R.outlet g = 0)
    (h : Earlier (widths E) ((pad R).act x) a (lifted α)) :
    ∃ γ, a = lifted γ ∧ Earlier (widths E) x γ α := by
  have h' := h
  obtain ⟨u,v,w,i,j,p⟩ := h'
  have hit : lifted α ∈ u ++ a :: (v ++ lifted α :: w) :=
    List.mem_append.mpr (.inr (List.mem_cons.mpr
      (.inr (List.mem_append.mpr (.inr (List.mem_cons_self ..))))))
  have occ : a ∈ u ++ a :: (v ++ lifted α :: w) :=
    List.mem_append.mpr (.inr (List.mem_cons_self ..))
  obtain ⟨m,g,e⟩ := recover p
  obtain ⟨l,r,rfl⟩ := List.append_of_mem ((e.contains α).mp hit)
  obtain ⟨b,c,t,f,q,v',_,d,_⟩ := e.locate
  rw [q] at p occ
  have m := before (simple_pad R s) ⟨i,j,p⟩ h occ
  have a' : Path (widths E) x (l ++ α :: r) := ⟨_,_,g⟩
  rw [d.empty k,List.append_nil,v'.clear (fun a b => free a (earlier_left a' b))] at m
  obtain ⟨c,y,rfl⟩ := List.mem_map.mp m
  exact ⟨_,rfl,earlier_left a' y⟩

theorem back (s : Simple x) (k : R.outlet β = 0)
    (free : ∀ g, Earlier (widths E) x β g → R.inlet g = 0 ∧ R.outlet g = 0)
    (h : Earlier (widths E) ((pad R).act x) (lifted β) a) :
    ∃ γ, a = lifted γ ∧ Earlier (widths E) x β γ := by
  have h' := h
  obtain ⟨u,v,w,i,j,p⟩ := h'
  have occ : a ∈ u ++ lifted β :: (v ++ a :: w) :=
    List.mem_append.mpr (.inr (List.mem_cons.mpr
      (.inr (List.mem_append.mpr (.inr (List.mem_cons_self ..))))))
  have hit : lifted β ∈ u ++ lifted β :: (v ++ a :: w) :=
    List.mem_append.mpr (.inr (List.mem_cons_self ..))
  obtain ⟨m,g,e⟩ := recover p
  obtain ⟨l,r,rfl⟩ := List.append_of_mem ((e.contains β).mp hit)
  obtain ⟨b,c,t,f,q,_,v',_,d⟩ := e.locate
  rw [q] at p occ
  have m := after (simple_pad R s) ⟨i,j,p⟩ h occ
  have b' : Path (widths E) x (l ++ β :: r) := ⟨_,_,g⟩
  rw [d.empty k,List.nil_append,v'.clear (fun a b => free a (earlier_right b' b))] at m
  obtain ⟨c,y,rfl⟩ := List.mem_map.mp m
  exact ⟨_,rfl,earlier_right b' y⟩

end Padding
end
end WeakUnits.Cells.Plane.Paths.Arms
