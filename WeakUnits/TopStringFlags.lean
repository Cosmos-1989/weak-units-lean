module
public import WeakUnits.BasedTopStrings

@[expose] public section

/-! # Flags of ideals for nonidentity factors with fixed endpoints -/

namespace WeakUnits.Rewriting.Computad
open Cube Marked
variable {P : Rules} {Z : Three P} {C : Computad Z}
    {x y : C.graph.Obj} {I : Type}

open Words Factorizations

def CutList (p : Path3 Z) (l : List (C.Top x y)) (u : List (Fin p.steps.length → Bool)) :=
  (events p).Matches (strip l) u

theorem cut_valid {p : Path3 Z} {l : List (C.Top x y)} {u} (h : CutList p l u) :
    Product (top3 Z) (strip l) (Cell3.ofPath p) :=
  (top3 Z).product_iff.mpr ((events p).matches_factors h)

/-- The flags describe exactly the lists of based factors. There is
no extra choice of an object at an intermediate cut. -/
def ByIdeals (a : C.Top x y) (p : Path3 Z) : Prop :=
  (∀ l, C.TopString l a ↔ ∃ u, CutList p l u ∧ ∀ v, CutList p l v → v = u) ∧
  (∀ u, Chain (precedes p.steps) u ↔ ∃ l : List (C.Top x y),
    CutList p l u ∧ ∀ k : List (C.Top x y), CutList p k u → k = l) ∧
  (∀ l u, CutList p l u → (l = [a] ↔ u = [])) ∧
  (∀ l k : List (C.Top x y), ∀ u v, CutList p l u → CutList p k v →
    (Finer (model3 Z) a.val (strip l) (strip k) ↔ u.Sublist v))

theorem by_ideals {a : C.Top x y} {p : Path3 Z}
    (e : a.val = Cell3.ofPath p) (h : 0 < p.steps.length) : ByIdeals a p := by
  obtain ⟨w,c,t,r⟩ := three_factorizations p h
  refine ⟨?_,?_,?_,?_⟩
  · intro l
    rw [string_iff,e]
    exact w _
  · intro u
    constructor
    · intro m
      obtain ⟨l,k,b⟩ := (c u).mp m
      have v := (top3 Z).product_iff.mpr ((events p).matches_factors k)
      rw [← e] at v
      obtain ⟨q,rfl,_⟩ := lift_product (C := C) v a.property
      exact ⟨q,k,fun _ s => strip_inj (b _ s)⟩
    · rintro ⟨l,m,_⟩
      exact (events p).matches_chain m
  · intro l u m
    have k := t _ _ m
    rw [← e] at k
    exact Iff.trans (show l = [a] ↔ strip l = [a.val] from
      ⟨fun h => h ▸ rfl,fun j => strip_inj (show strip l = strip [a] from j)⟩) k
  intro l k u v h g
  rw [e]
  exact r _ _ _ _ h g

end WeakUnits.Rewriting.Computad
