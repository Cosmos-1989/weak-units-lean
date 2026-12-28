module
public import WeakUnits.Pairing

@[expose] public section

/-! # The names in a lower product are determined by the simultaneous cuts -/

namespace WeakUnits.Cutting.Book
open Words Rewriting
variable {G C : Type} {M : Model G C} {K : Book M} {x y : C}
    {mul : C → C → C}

/-- The two projections of a cut can separate any two different tags. -/
theorem tag_ext {i j : K.E x ⊕ K.E y} (h : ∀ u : K.Pair x, ∀ v : K.Pair y,
    Sum.elim u.mark v.mark i = Sum.elim u.mark v.mark j) : i = j := by
  obtain ⟨m,l⟩ := K.full x
  obtain ⟨n,r⟩ := K.empty y
  cases i with
  | inl i =>
    cases j with
    | inl j => exact congrArg Sum.inl (K.detect fun t => h t n)
    | inr j =>
      have a : true = false := (l i).symm.trans ((h m n).trans (r j))
      contradiction
  | inr i =>
    cases j with
    | inr j => exact congrArg Sum.inr (K.detect fun t => h m t)
    | inl j =>
      have a : true = false := (l j).symm.trans ((h m n).symm.trans (r i))
      contradiction

namespace Pairing
variable (P : K.Pairing mul x y)
include P

theorem name_injective : Function.Injective P.name := by
  intro i j e
  exact tag_ext fun u v => (P.mark u v i).symm.trans
    ((congrArg (Pair.mark (K := K) ⟨_,_,P.seq u v⟩) e).trans (P.mark u v j))

theorem name_unique (Q : K.Pairing mul x y) : P.name = Q.name := by
  funext i
  obtain ⟨j,z⟩ := P.all (Q.name i)
  have b : j = i := tag_ext fun u v => (P.mark u v j).symm.trans
    ((congrArg (Pair.mark (K := K) ⟨_,_,P.seq u v⟩) z).trans (Q.mark u v i))
  exact b ▸ z

end Pairing

end WeakUnits.Cutting.Book
