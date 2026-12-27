module
public import WeakUnits.ExteriorRank

@[expose] public section

/-! # Transmission of a box colouring through directed paths -/

namespace WeakUnits.Cells.Plane.Paths.Arms
open Native Band Panel
variable {O : Type} {U : Layer (objects O).next} {D : Widths U}
    {G K : U.Ends → Type} {x y z u v w : Tile G}
    {α β γ δ : Sigma G} {i j k : Nat} {l m n : List (Sigma G)}
noncomputable section

namespace Colour
variable {χ : Sigma G → Prop} {r s : Prop}

def Fixed (D : Widths U) (x : Tile G) (χ : Sigma G → Prop) :=
  ∀ ⦃a b⦄, Earlier D x a b → χ a = χ b

theorem connected_steps (h : ∀ ⦃a b⦄, Adjacent D x a b → χ a = χ b) :
    Fixed D x χ := by
  rintro a b ⟨l,m,n,p⟩
  induction m generalizing a l with
  | nil => exact h ⟨l,n,p⟩
  | cons c m ih =>
    refine (h (a := a) (b := c) ⟨l,m ++ b :: n,p⟩).trans ?_
    apply ih (l ++ [a])
    rw [List.append_assoc,List.singleton_append]
    exact p

theorem Fixed.restrict (h : Fixed D y χ) (p : Subword x y) : Fixed D x χ :=
  fun _ _ e => h (e.lift p)

def At (D : Widths U) (χ : Sigma G → Prop) (x : Tile G) (i j : Nat) (r : Prop) :=
  ∃ l a, travel D x i j l ∧ a ∈ l ∧ χ a = r

def Solid (χ : Sigma G → Prop) (x : Tile G) (r : Prop) :=
  ∀ ⦃a⦄, Present x a → χ a = r

theorem Solid.on_path (h : Solid χ x r) (p : travel D x i j l) : At D χ x i j r := by
  have e := nonempty p
  cases l with
  | nil => exact (Nat.lt_irrefl 0 e).elim
  | cons a l => exact ⟨_,_,p,List.mem_cons_self ..,h (present p (List.mem_cons_self ..))⟩

theorem Solid.join {d} (h : Solid χ x r) (k : Solid χ y r)
    (p : Product (free U.next G) d x y z) : Solid χ z r :=
  fun _ e => ((present_sum p).mp e).elim (fun u => h u) (fun v => k v)

theorem match_at (p : Vt x y z) (c : Fixed D z χ)
    (a : At D χ x i j r) (b : At D χ y j k s) : r = s := by
  obtain ⟨l,u,f,q,rfl⟩ := a
  obtain ⟨m,v,g,t,rfl⟩ := b
  obtain ⟨d,e,rfl⟩ := List.append_of_mem q
  obtain ⟨a,b,rfl⟩ := List.append_of_mem t
  apply c
  refine ⟨d,e ++ a,b,i,k,?_⟩
  rw [vertical D p]
  exact ⟨j,_,_,f,g,by simp only [List.append_assoc,List.cons_append]⟩

abbrev First (D : Widths U) (χ : Sigma G → Prop) (x : Tile G) (r : Prop) := At D χ x 0 0 r

theorem First.across (p : H x y z) (h : First D χ x r) : First D χ z r := by
  obtain ⟨l,a,f,v⟩ := h
  exact ⟨l,a,by rw [horizontal D p]; exact .inl f,v⟩

theorem First.down (p : Vt x y z) (h : First D χ x r) : First D χ z r := by
  obtain ⟨l,a,f,q,e⟩ := h
  obtain ⟨m,g⟩ := first D y
  exact ⟨l ++ m,a,by rw [vertical D p]; exact ⟨_,_,_,f,g,rfl⟩,
    List.mem_append.mpr (.inl q),e⟩

end Colour
end
end WeakUnits.Cells.Plane.Paths.Arms
