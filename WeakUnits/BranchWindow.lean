module
public import WeakUnits.TripleAlignment

@[expose] public section

/-! # The interval of inputs feeding a distinguished operation -/
namespace WeakUnits.Cells.Plane
open Native
variable {O : Type} {U : Layer (objects O).next} {V : Layer U.next}
noncomputable section

namespace Paths
variable {G : U.Ends → Type}
    {x y z t a b c u v : Tile G} {D : Widths U}
    {i j k p q r s : Nat} {l m n h : List (Sigma G)}

variable {α β γ δ : Sigma G}

/-- `AtInputs D y α i j` records both the offset and the width. -/
def AtInputs (D : Widths U) (y : Tile G) (α : Sigma G) (i j : Nat) :=
  ∀ k, Feeds D y α k ↔ i ≤ k ∧ k < i+j

namespace AtInputs

theorem atom (D : Widths U) (α : Sigma G) :
    AtInputs D (Tile.symbol α.2) α 0 (D.len (Tile.symbol α.2).src) := by
  intro k
  rw [Nat.zero_add (D.len (Tile.symbol α.2).src)]
  constructor
  · intro p
    exact ⟨Nat.zero_le _,p.bound_in⟩
  exact fun h => ⟨0,[],[],h.2,D.pos _,rfl⟩

theorem occurs (p : AtInputs D x α i j) (h : 0 < j) : Present x α :=
  ((p i).mpr ⟨Nat.le_refl _,Nat.lt_add_of_pos_right h⟩).occurs

theorem left (e : H x y z) (s : Simple z) (u : Present x α) (p : AtInputs D x α i j) :
    AtInputs D z α i j := by
  intro k
  rw [← p k]
  constructor
  · rintro ⟨r,l,m,g⟩
    rw [horizontal D e] at g
    rcases g with g|⟨_,_,_,_,g⟩
    · exact ⟨_,_,_,g⟩
    exact (s.disjoint e u (at_mark g)).elim
  rintro ⟨r,l,m,g⟩
  exact ⟨r,l,m,by rw [horizontal D e]; exact .inl g⟩

theorem right (e : H x y z) (s : Simple z) (u : Present y α) (p : AtInputs D y α i j) :
    AtInputs D z α (D.len x.src + i) j := by
  intro k
  constructor
  · rintro ⟨r,l,m,g⟩
    rw [horizontal D e] at g
    rcases g with g|⟨t,_,rfl,_,g⟩
    · exact (s.disjoint e (at_mark g) u).elim
    have := (p t).mp ⟨_,_,_,g⟩
    omega
  intro h
  obtain ⟨r,l,m,g⟩ := (p (k-D.len x.src)).mpr (by omega)
  refine ⟨D.len x.tgt+r,l,m,?_⟩
  rw [horizontal D e]
  exact .inr ⟨_,_,by omega,rfl,g⟩

theorem below (e : Vt x y z) (s : Simple z) (u : Present x α) (p : AtInputs D x α i j) :
    AtInputs D z α i j := by
  intro k
  rw [← p k]
  constructor
  · rintro ⟨r,l,m,g⟩
    obtain ⟨_,_,_,v,_,_⟩ := at_left e s u g
    exact ⟨_,_,_,v⟩
  rintro ⟨r,l,m,g⟩
  obtain ⟨a,b,t⟩ := start D y (e.vertical.2.1 ▸ (bound D x g).2)
  refine ⟨a,l,m++b,?_⟩
  rw [vertical D e]
  exact ⟨_,_,_,g,t,by rw [List.append_assoc,List.cons_append]⟩
end AtInputs

end Paths

end
end WeakUnits.Cells.Plane
