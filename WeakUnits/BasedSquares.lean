module
public import WeakUnits.WalkComputad

@[expose] public section

/-! # Signed square faces and the path presentation in every hom -/

namespace WeakUnits.Rewriting.Computad
open Cube Marked
variable {P : Rules} {Z : Three P} {C : Computad Z}
    {x y : C.graph.Obj} {I : Type}

/-- Quotient map on the legal paths with two fixed object endpoints. -/
def readPath (C : Computad Z) {x y : C.graph.Obj} (p : Path3 Z)
    (h : C.graph.Walk x p.src.src y) : C.Top x y := ⟨Cell3.ofPath p,h⟩

theorem square_face {s : I → Bool} {i j : I} (h : i ≠ j) (D : Cube Z I)
    (S : Square Z) (a : S.row (s j) = D.edge s i) (b : S.col (s i) = D.edge s j) :
    D.face s (duo i j) (duo_inj h) = S := by
  apply Cube.square_ext (i := s i) (j := s j)
  · rw [a,← Cube.row_eq _ (s i),← show s ∘ duo i j = duo (s i) (s j) from by
      funext v; cases v <;> rfl,edge_face]
    rfl
  · rw [b,← Cube.col_eq _ _ (s j),← show s ∘ duo i j = duo (s i) (s j) from by
      funext v; cases v <;> rfl,edge_face]
    rfl

/-- Lemma 3.1. The cube restricts to each prescribed square, with
no need to choose a compatible system of opposite faces. -/
theorem lemma_3_1 (C : Computad Z) (x y : C.graph.Obj) :
    (∀ a : C.Top x y, ∃ p h, C.readPath p h = a) ∧
    (∀ p q : Path3 Z, ∀ u v, C.readPath (x := x) (y := y) p u = C.readPath q v ↔
      p.src = q.src ∧ Exchange3 p.steps q.steps) ∧
    (∀ a b : Action Z, Compatible a true b false ↔
      ∃ c d, Swap a b c d ∧ ∀ c' d', Swap a b c' d' → c' = c ∧ d' = d) ∧
    (∀ (I : Type) (s : I → Bool) (u : I → Action Z) (r : C.Two x y),
      (∀ i, (u i).atSide (s i) = r.val) →
      (∀ i j, i ≠ j → Compatible (u i) (s i) (u j) (s j)) →
      ∃ D : Cube Z I, D.vertex s = r.val ∧ (∀ i, D.edge s i = u i) ∧
        (∀ T : Cube Z I, T.vertex s = r.val → (∀ i, T.edge s i = u i) → T = D) ∧
        (∀ t, C.graph.Walk x (D.vertex t).src y) ∧
        ∀ i j (h : i ≠ j) (S : Square Z), S.row (s j) = u i → S.col (s i) = u j →
          D.face s (duo i j) (duo_inj h) = S) := by
  refine ⟨?_,?_,?_,?_⟩
  · rintro ⟨a,k⟩
    obtain ⟨p,rfl⟩ := a.rep
    exact ⟨p,k,rfl⟩
  · exact fun _ _ _ _ => ⟨fun e => Cell3.eq.mp (congrArg Subtype.val e),
      fun e => Subtype.ext (Cell3.eq.mpr e)⟩
  · intro a b
    constructor
    · intro k
      obtain ⟨c,d,h⟩ := swappable.mpr k
      exact ⟨c,d,h,fun _ _ k => k.unique h⟩
    · rintro ⟨_,_,h,_⟩
      exact h.middle
  · intro I s u r inc pair
    obtain ⟨D,h,m,k⟩ := Cube.assemble _ u s inc pair
    refine ⟨D,h,m,k,?_,?_⟩
    · intro t
      rw [D.src_vertex,← D.src_vertex s,h]
      exact r.property
    intro i j v S a b
    exact square_face v D S (a.trans (m i).symm) (b.trans (m j).symm)

end WeakUnits.Rewriting.Computad
