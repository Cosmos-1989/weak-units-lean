module
public import WeakUnits.PredecessorHeight

@[expose] public section

/-! # Input positions reaching a fixed marked operation -/
namespace WeakUnits.Cells.Plane
open Native
variable {O : Type} {U : Layer (objects O).next} {V : Layer U.next}
noncomputable section

namespace Paths
variable {G : U.Ends → Type}
    {x y z t a b c u v : Tile G} {D : Widths U}
    {i j k p q r s : Nat} {l m n h : List (Sigma G)}

variable {α β γ δ : Sigma G}

def Feeds (D : Widths U) (x : Tile G) (α : Sigma G) (i : Nat) :=
  ∃ j l m, travel D x i j (l ++ α :: m)

theorem Feeds.bound_in (p : Feeds D x α i) : i < D.len x.src := by
  obtain ⟨_,_,_,h⟩ := p
  exact (bound _ _ h).1

theorem Feeds.occurs (p : Feeds D x α i) : Present x α := by
  obtain ⟨_,_,_,h⟩ := p
  exact at_mark h

theorem mem_of_mark (p : 0 < tally (mark α) l) : α ∈ l := by
  induction l with
  | nil => exact (Nat.lt_irrefl 0 p).elim
  | cons a l ih =>
    rw [tally_cons,mark_single] at p
    split at p
    · subst a; exact List.mem_cons_self ..
    exact List.mem_cons.mpr (.inr (ih (by omega)))

theorem Present.feeds (D : Widths U) (p : Present x α) : ∃ i, Feeds D x α i := by
  obtain ⟨i,j,l,h,t⟩ := reaches D (mark α) p
  obtain ⟨a,b,rfl⟩ := List.append_of_mem (mem_of_mark t)
  exact ⟨i,j,a,b,h⟩

theorem Feeds.before (p : Vt a b c) (h : Feeds D b α j) (k : travel D a i j l) :
    Feeds D c α i := by
  obtain ⟨r,m,n,e⟩ := h
  refine ⟨r,l++m,n,?_⟩
  rw [List.append_assoc,vertical D p]
  exact ⟨j,_,_,k,e,rfl⟩

theorem Feeds.prior (p : Vt a b c) (h : Feeds D b α j) (k : travel D a i j l) (v : γ ∈ l) :
    Earlier D c γ α := by
  obtain ⟨r,m,n,e⟩ := h
  apply earlier_left (l := l ++ m) (m := n) _ (List.mem_append.mpr (.inl v))
  refine ⟨i,r,?_⟩
  rw [List.append_assoc,vertical D p]
  exact ⟨j,_,_,k,e,rfl⟩

theorem Feeds.through (p : Vt a b c) (s : Simple c) (k : Present b α) :
    Feeds D c α i ↔ ∃ j l, travel D a i j l ∧ Feeds D b α j := by
  constructor
  · rintro ⟨r,m,n,e⟩
    obtain ⟨j,u,v,h,t,_⟩ := at_right p s k e
    exact ⟨j,u,h,r,v,n,t⟩
  rintro ⟨_,_,t,e⟩
  exact e.before p t

theorem Shield.height_up (h : Vt a b c) (p : Subword c x) (q : Present b α) :
    Shield.height D x α c < Shield.height D x α b := by
  obtain ⟨j,r⟩ := q.feeds D
  obtain ⟨i,l,v⟩ := finish D a (h.vertical.2.1.symm ▸ r.bound_in)
  have g := nonempty v
  obtain _|⟨t,l⟩ := l
  · exact (Nat.lt_irrefl 0 g).elim
  have e := Shield.red_pos (present v (List.mem_cons_self ..))
    ((r.prior h v (List.mem_cons_self ..)).lift p)
  have l := Nat.le_trans (Shield.red_le D x α c) p.area_le
  rw [(Shield.red D x α).add h] at l
  unfold Shield.height
  rw [(Shield.red D x α).add h]
  omega

end Paths

end
end WeakUnits.Cells.Plane
