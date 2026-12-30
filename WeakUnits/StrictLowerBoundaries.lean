module
public import WeakUnits.StrictSequentialComposition

@[expose] public section

/-! # Boundary and existence formulas for the lower strict products -/
namespace WeakUnits.StrictTower.Globes
open Theta Theta.Site Theta.Collapse Theta.Collapse.Wreath Theta.Strings
noncomputable section
variable {V : Cartesian} {n : Nat} {A : Enriched V} {a b c : A.Obj}
    {D : Description V n} {F : Family V} {x : (theta n).Obj}

variable (T : (strict 3).Obj)

def pathSide (e : Bool) (x : TopCells 3 T) :=
  side 3 1 e T (side 3 2 false T x)

def vertexSide (e : Bool) (x : TopCells 3 T) :=
  side 3 0 e T (pathSide T false x)

variable {T} {s t u : TopCells 3 T}

theorem row_exists (h : vertexSide T true s = vertexSide T false t) :
    ∃ u, axis₀ 2 T s t u := by
  change Enriched (strict 2) at T
  change Slot (cells 2 2) T at s t
  obtain ⟨i,j,f⟩ := s
  obtain ⟨k,l,g⟩ := t
  change j = k at h
  subst k
  exact ⟨_,i,j,l,f,g,rfl,rfl,rfl⟩

theorem row_boundary (h : axis₀ 2 T s t u) :
    vertexSide T true s = vertexSide T false t ∧
    vertexSide T false u = vertexSide T false s ∧ vertexSide T true u = vertexSide T true t := by
  obtain ⟨i,j,k,f,g,rfl,rfl,rfl⟩ := h
  exact ⟨rfl,rfl,rfl⟩

theorem row_inside {A : (strict 2).Obj} {p q : TopCells 2 A}
    (h : side 2 0 true A (side 2 1 false A p) = side 2 0 false A (side 2 1 false A q)) :
    ∃ r, axis₀ 1 A p q r := by
  change Enriched (strict 1) at A
  change Slot (cells 1 1) A at p q
  obtain ⟨i,j,f⟩ := p
  obtain ⟨k,l,g⟩ := q
  change j = k at h
  subst k
  exact ⟨_,i,j,l,f,g,rfl,rfl,rfl⟩

theorem column_exists (h : pathSide T true s = pathSide T false t) :
    ∃ u, axis₁ 1 T s t u := by
  change Enriched (strict 2) at T
  change Slot (cells 2 2) T at s t
  obtain ⟨i,j,f⟩ := s
  obtain ⟨k,l,g⟩ := t
  change Slot.mk (F := cells 2 0) (A := T) i j (side 2 0 true _ (side 2 1 false _ f)) =
    Slot.mk k l (side 2 0 false _ (side 2 1 false _ g)) at h
  obtain ⟨rfl,rfl,e⟩ := Slot.mk.inj h
  obtain ⟨z,v⟩ := row_inside (p := f) (q := g) (eq_of_heq e)
  exact ⟨_,i,j,f,g,z,rfl,rfl,rfl,v⟩

theorem column_boundary (h : axis₁ 1 T s t u) :
    pathSide T true s = pathSide T false t ∧
    pathSide T false u = pathSide T false s ∧ pathSide T true u = pathSide T true t := by
  obtain ⟨i,j,f,g,k,rfl,rfl,rfl,a⟩ := h
  obtain ⟨v,w,r,s,t,rfl,rfl,rfl⟩ := a
  exact ⟨rfl,rfl,rfl⟩

end
end WeakUnits.StrictTower.Globes
