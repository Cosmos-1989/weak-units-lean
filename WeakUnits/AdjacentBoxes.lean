module
public import WeakUnits.WholeSides

@[expose] public section

/-! # Pairs of consecutive operations lie on internal wires -/
namespace WeakUnits.Cells.Plane
open Native
variable {O : Type} {U : Layer (objects O).next} {V : Layer U.next}
noncomputable section

namespace Paths
variable {G : U.Ends → Type}
    {x y z t a b c u v : Tile G} {D : Widths U}
    {i j k p q r s : Nat} {l m n h : List (Sigma G)}

variable {α β γ δ : Sigma G}

def Adjacent (D : Widths U) (x : Tile G) (a b : Sigma G) :=
  ∃ l m, Path D x (l ++ a :: b :: m)

theorem Earlier.not_input (s : Simple x) (v : Earlier D x α β) : ¬ ExteriorIn D x β := by
  obtain ⟨l,m,n,p⟩ := v
  rintro ⟨h,q⟩
  have r : Path D x ((l ++ α :: m) ++ β :: n) :=
    by rw [List.append_assoc,List.cons_append]; exact p
  have t := (Path.sides_at (n := []) s r q).1.1.mpr rfl
  cases (List.append_eq_nil_iff.mp t).2

theorem Earlier.not_output (s : Simple x) (v : Earlier D x α β) : ¬ ExteriorOut D x α := by
  obtain ⟨l,m,n,p⟩ := v
  rintro ⟨h,q⟩
  have t := (Path.sides_at (h := []) s p q).1.2.mpr rfl
  cases (List.append_eq_nil_iff.mp t).2

namespace Adjacent

theorem earlier (h : Adjacent D x α β) : Earlier D x α β := by
  obtain ⟨l,m,p⟩ := h
  exact ⟨l,[],m,p⟩

theorem next (s : Simple x) (h : Adjacent D x α β) (a : unary D (Tile.symbol α.2))
    (v : Earlier D x α γ) : β = γ ∨ Earlier D x β γ := by
  obtain ⟨l,m,p⟩ := h
  obtain ⟨r,t,u,q⟩ := v
  have f := ((Path.sides_at s p q).2 a).2
  cases t with
  | nil => exact .inl (Option.some.inj f)
  | cons b t =>
    obtain rfl := (show β = b from Option.some.inj f)
    exact .inr ⟨r ++ [α],t,u,by rw [List.append_assoc,List.singleton_append]; exact q⟩

theorem prev (s : Simple x) (h : Adjacent D x α β) (b : unary D (Tile.symbol β.2))
    (v : Earlier D x γ β) : α = γ ∨ Earlier D x γ α := by
  obtain ⟨l,m,p⟩ := h
  obtain ⟨r,t,u,q⟩ := v
  have i : Path D x ((l ++ [α]) ++ β :: m) :=
    by rw [List.append_assoc,List.singleton_append]; exact p
  have j : Path D x ((r ++ γ :: t) ++ β :: u) :=
    by rw [List.append_assoc,List.cons_append]; exact q
  have f := ((Path.sides_at s i j).2 b).1
  have e : (l ++ [α]).getLast? = some α := List.getLast?_eq_some_iff.mpr ⟨_,rfl⟩
  rw [e,List.getLast?_append,List.getLast?_cons] at f
  cases g : t.getLast? with
  | none =>
    rw [g] at f
    exact .inl (Option.some.inj f)
  | some c =>
    rw [g] at f
    obtain rfl := (show α = c from Option.some.inj f)
    obtain ⟨d,rfl⟩ := List.getLast?_eq_some_iff.mp g
    exact .inr ⟨r,d,β :: u,by simpa only [List.append_assoc,List.singleton_append] using q⟩

end Adjacent

end Paths

end
end WeakUnits.Cells.Plane
