module
public import WeakUnits.RealPadding

@[expose] public section

/-! # Restriction of precedence to the factors of a planar product -/
namespace WeakUnits.Cells.Plane
open Native
variable {O : Type} {U : Layer (objects O).next} {V : Layer U.next}
noncomputable section

namespace Paths
variable {G : U.Ends → Type}
    {x y z t a b c u v : Tile G} {D : Widths U}
    {i j k p q r s : Nat} {l m n h : List (Sigma G)}

variable {α β γ δ : Sigma G}

theorem Present.up (e : Present x α) (u : Subword x y) : Present y α :=
  Nat.lt_of_lt_of_le e (u.nonincrease _)

theorem Present.singleton (a : Sigma G) : Present (Tile.symbol a.2) a := by
  unfold Present
  rw [Weight.single,mark_self]
  exact Nat.zero_lt_one

theorem Present.of_singleton {w} {g : G w} (e : Present (Tile.symbol g) α) : α = ⟨w,g⟩ := by
  unfold Present at e
  rw [Weight.single,mark_single α ⟨w,g⟩] at e
  split at e
  · exact Eq.symm ‹_›
  omega

namespace Earlier

theorem first (e : Earlier D x α β) : Present x α := by
  obtain ⟨_,_,_,_,_,h⟩ := e
  exact at_mark h

theorem last (e : Earlier D x α β) : Present x β := by
  obtain ⟨l,m,n,_,_,h⟩ := e
  exact present h (List.mem_append.mpr (.inr (List.mem_cons.mpr
    (.inr (List.mem_append.mpr (.inr (List.mem_cons_self ..)))))))

theorem horiz (p : H x y z) : Earlier D z α β ↔ Earlier D x α β ∨ Earlier D y α β := by
  constructor
  · rintro ⟨l,m,n,r⟩
    exact ((Path.horiz p).mp r).imp (fun h => ⟨l,m,n,h⟩) (fun h => ⟨l,m,n,h⟩)
  rintro (⟨l,m,n,r⟩|⟨l,m,n,r⟩)
  · exact ⟨l,m,n,(Path.horiz p).mpr (.inl r)⟩
  exact ⟨l,m,n,(Path.horiz p).mpr (.inr r)⟩

theorem in_left (p : Vt x y z) (u : Simple z) (v : Present x β)
    (e : Earlier D z α β) : Earlier D x α β := by
  obtain ⟨l,m,n,i,j,h⟩ := e
  have t : travel D z i j ((l ++ α :: m) ++ β :: n) := by
    rw [List.append_assoc,List.cons_append]; exact h
  obtain ⟨k,a,b,h,_,_⟩ := at_left p u v t
  rw [List.append_assoc,List.cons_append] at h
  exact ⟨_,_,_,_,_,h⟩

theorem in_right (p : Vt x y z) (u : Simple z) (v : Present y α)
    (e : Earlier D z α β) : Earlier D y α β := by
  obtain ⟨l,m,n,i,j,h⟩ := e
  obtain ⟨_,_,_,_,h,_⟩ := at_right p u v h
  exact ⟨_,_,_,_,_,h⟩

theorem no_reverse (p : Vt x y z) (u : Simple z) (l : Present y α) (r : Present x β) :
    ¬ Earlier D z α β :=
  fun e => u.disjoint p (e.in_left p u r).first l

theorem extend_left (p : Vt x y z) (e : Earlier D x α β) : Earlier D z α β := by
  obtain ⟨l,m,n,r⟩ := e
  obtain ⟨t,h⟩ := Path.after p r
  rw [List.append_assoc,List.cons_append,List.append_assoc,List.cons_append] at h
  exact ⟨_,_,_,h⟩

theorem extend_right (p : Vt x y z) (e : Earlier D y α β) : Earlier D z α β := by
  obtain ⟨l,m,n,r⟩ := e
  obtain ⟨t,h⟩ := Path.before p r
  exact ⟨t++l,m,n,by rw [List.append_assoc]; exact h⟩
end Earlier

end Paths

end
end WeakUnits.Cells.Plane
