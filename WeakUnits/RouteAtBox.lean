module
public import WeakUnits.UniqueBoxes

@[expose] public section

/-! # Locating a specified letter in a path through a vertical product -/
namespace WeakUnits.Cells.Plane
open Native
variable {O : Type} {U : Layer (objects O).next} {V : Layer U.next}
noncomputable section

namespace Paths
variable {G : U.Ends → Type}
    {x y z t a b c u v : Tile G} {D : Widths U}
    {i j k p q r s : Nat} {l m n h : List (Sigma G)}

variable {α β γ δ : Sigma G}

theorem at_mark (p : travel D x i j (l ++ α :: m)) : Present x α :=
  present p (List.mem_append.mpr (.inr (List.mem_cons_self ..)))

theorem at_single {w} {g : G w} (p : travel D (Tile.symbol g) i j (l ++ α :: m)) :
    l = [] ∧ α = ⟨w,g⟩ ∧ m = [] := by
  rw [single] at p
  rcases List.append_eq_singleton_iff.mp p.2.2 with ⟨rfl,h⟩ | ⟨_,h⟩
  · exact ⟨rfl,List.cons.inj h⟩
  contradiction

theorem at_seq (p : Vt x y z) (e : travel D z i j (l ++ α :: m)) :
    (∃ k a b, travel D x i k (l ++ α :: a) ∧ travel D y k j b ∧ m = a ++ b) ∨
    (∃ k a b, travel D x i k a ∧ travel D y k j (b ++ α :: m) ∧ l = a ++ b) := by
  rw [vertical D p] at e
  obtain ⟨k,r,t,h,g,q⟩ := e
  rcases List.append_eq_append_iff.mp q with ⟨u,rfl,d⟩|⟨u,rfl,rfl⟩
  · rcases List.cons_eq_append_iff.mp d with ⟨rfl,rfl⟩|⟨v,rfl,vd⟩
    · rw [List.append_nil] at h
      exact .inr ⟨k,l,[],h,g,(List.append_nil _).symm⟩
    exact .inl ⟨k,v,t,h,g,vd⟩
  exact .inr ⟨k,r,u,h,g,rfl⟩

theorem present_sum {i} (p : Product (free U.next G) i x y z) :
    Present z α ↔ Present x α ∨ Present y α := by
  unfold Present
  rw [(mark α).add p]
  omega

theorem at_left (p : Vt x y z) (s : Simple z) (h : Present x α)
    (e : travel D z i j (l ++ α :: m)) :
    ∃ k a b, travel D x i k (l ++ α :: a) ∧ travel D y k j b ∧ m = a ++ b := by
  rcases at_seq p e with e | ⟨_,_,_,_,w,_⟩
  · exact e
  exact (s.disjoint p h (at_mark w)).elim

theorem at_right (p : Vt x y z) (s : Simple z) (h : Present y α)
    (e : travel D z i j (l ++ α :: m)) :
    ∃ k a b, travel D x i k a ∧ travel D y k j (b ++ α :: m) ∧ l = a ++ b := by
  rcases at_seq p e with ⟨_,_,_,w,_⟩ | e
  · exact (s.disjoint p (at_mark w) h).elim
  exact e

end Paths

end
end WeakUnits.Cells.Plane
