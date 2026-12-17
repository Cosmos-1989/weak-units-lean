module
public import WeakUnits.WordFactors

@[expose] public section

/-! # Equality of actual factors is precisely exchange within each factor -/
namespace WeakUnits.Words
variable {G C : Type} {M : Model G C} {l k : List G} {p q : List C}
    {K L : List Nat} {i : Nat}

namespace Blocks

theorem move (h : Blocks M l K p) (t : Adjacent M.rule i l k) (f : i ∉ K) :
    Blocks M k K p := by
  induction h generalizing i k with
  | one pos g =>
    exact .one (List.length_pos_iff.mp (t.length ▸ List.length_pos_iff.mpr pos)) (M.changes g t)
  | @more l r K a p pos g b ih =>
    have ne : i ≠ l.length := fun e => f (e.symm ▸ List.mem_cons_self)
    by_cases bound : i < l.length
    · obtain ⟨u,m,rfl⟩ := t.left bound
      have len := m.length
      rw [len]
      exact .more (List.length_pos_iff.mp (len ▸ List.length_pos_iff.mpr pos)) (M.changes g m) b
    obtain ⟨j,u,rfl,m,rfl⟩ := t.right (by omega)
    have outside : j ∉ K := fun e => f (List.mem_cons_of_mem _
      (List.mem_map.mpr ⟨j,e,rfl⟩))
    exact .more pos g (ih m outside)

theorem transport (h : Blocks M l K p) (g : Locked M.rule K l k) : Blocks M k K p := by
  induction g with
  | refl => exact h
  | one e m => exact h.move e m
  | trans _ _ ih jh => exact jh (ih h)

theorem same (h : Blocks M l K p) (g : Blocks M k L p) :
    K = L ∧ Locked M.rule K l k := by
  induction h generalizing k L with
  | one pos t =>
    cases g with
    | one _ u => exact ⟨rfl,M.same t u⟩
    | more _ _ m => exact False.elim (m.nonempty.2 rfl)
  | @more l r K a p pos t u ih =>
    cases g with
    | one => exact False.elim (u.nonempty.2 rfl)
    | @more k v L _ _ _ h g =>
      obtain ⟨rfl,b⟩ := ih g
      have x := M.same t h
      have e := x.length
      refine ⟨by rw [e],(x.left r K).trans ?_⟩
      rw [e]
      exact b.right k

theorem equality (h : Blocks M l K p) (g : Blocks M k L q) :
    p = q ↔ K = L ∧ Locked M.rule K l k := by
  constructor
  · rintro rfl; exact h.same g
  · rintro ⟨rfl,e⟩; exact (h.transport e).unique g

end Blocks

end WeakUnits.Words
