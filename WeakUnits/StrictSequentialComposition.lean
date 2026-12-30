module
public import WeakUnits.InternalCompositionAxes

@[expose] public section

/-! # Exactly the matching two-faces admit top composition -/
namespace WeakUnits.StrictTower.Globes
open Theta Theta.Site Theta.Collapse Theta.Collapse.Wreath Theta.Strings
noncomputable section
variable {V : Cartesian} {n : Nat} {A : Enriched V} {a b c : A.Obj}
    {D : Description V n} {F : Family V} {x : (theta n).Obj}

theorem outer_exists {T : (strict 1).Obj} {s t : TopCells 1 T}
    (h : side 1 0 true T s = side 1 0 false T t) :
    ∃ u, axis₀ 0 T s t u := by
  change Enriched sets at T
  change Slot elements T at s t
  obtain ⟨i,j,f⟩ := s
  obtain ⟨k,l,g⟩ := t
  change j = k at h
  subst k
  exact ⟨_,i,j,l,f,g,rfl,rfl,rfl⟩

theorem within_exists {T : (strict 2).Obj} {s t : TopCells 2 T}
    (h : side 2 1 true T s = side 2 1 false T t) :
    ∃ u, axis₁ 0 T s t u := by
  change Enriched (strict 1) at T
  change Slot (cells 1 1) T at s t
  obtain ⟨i,j,f⟩ := s
  obtain ⟨k,l,g⟩ := t
  change Slot.mk (F := cells 1 0) (A := T) i j (side 1 0 true _ f) =
    Slot.mk k l (side 1 0 false _ g) at h
  obtain ⟨rfl,rfl,e⟩ := Slot.mk.inj h
  obtain ⟨z,v⟩ := outer_exists (eq_of_heq e)
  exact ⟨_,i,j,f,g,z,rfl,rfl,rfl,v⟩

theorem top_exists {T : (strict 3).Obj} {s t : TopCells 3 T}
    (h : side 3 2 true T s = side 3 2 false T t) :
    ∃ u, axis₂ 0 T s t u := by
  change Enriched (strict 2) at T
  change Slot (cells 2 2) T at s t
  obtain ⟨i,j,f⟩ := s
  obtain ⟨k,l,g⟩ := t
  change Slot.mk (F := cells 2 1) (A := T) i j (side 2 1 true _ f) =
    Slot.mk k l (side 2 1 false _ g) at h
  obtain ⟨rfl,rfl,e⟩ := Slot.mk.inj h
  obtain ⟨z,v⟩ := within_exists (eq_of_heq e)
  exact ⟨_,i,j,f,g,z,rfl,rfl,rfl,v⟩

theorem top_boundary {T : (strict 3).Obj} {s t u : TopCells 3 T} (h : axis₂ 0 T s t u) :
    side 3 2 true T s = side 3 2 false T t ∧
    side 3 2 false T u = side 3 2 false T s ∧ side 3 2 true T u = side 3 2 true T t := by
  obtain ⟨i,j,f,g,k,rfl,rfl,rfl,a⟩ := h
  obtain ⟨v,w,r,s,t,rfl,rfl,rfl,b⟩ := a
  obtain ⟨u,l,m,p,q,rfl,rfl,rfl⟩ := b
  exact ⟨rfl,rfl,rfl⟩

end
end WeakUnits.StrictTower.Globes
