module
public import WeakUnits.JoinFinite

@[expose] public section

/-!
# Bounded inverse ranks of subdivision diagrams

The rank of a decomposition counts all of its refinements, including
itself, in a fixed exhaustive list. A proper refinement strictly decreases
this count even if the list contains repetitions. The order and bound
below have the orientation used by the presentation of one arrow.
-/
namespace WeakUnits.Join
open WeakUnits.CutMaps
variable {I : Thin}

namespace FiniteOrder
variable (h : FiniteOrder I)

noncomputable def rank (i : I.Obj) : Nat := by
  classical
  exact (h.finite.choose.filter (fun j => decide (I.le i j))).length

noncomputable def depth : Nat := h.finite.choose.length + 1

theorem pos (i : I.Obj) : 0 < h.rank i := by
  classical
  exact List.length_pos_iff_exists_mem.mpr ⟨i,List.mem_filter.mpr
    ⟨h.finite.choose_spec i,decide_eq_true (I.refl i)⟩⟩

theorem bound (i : I.Obj) : h.rank i < h.depth :=
  Nat.lt_succ_of_le (List.length_filter_le _ _)

theorem strict {i j : I.Obj} (e : I.le i j) (ne : i ≠ j) : h.rank j < h.rank i := by
  classical
  apply Factorizations.strict_index _ _ h.finite.choose_spec
  constructor
  · exact fun _ a => decide_eq_true (I.trans e (of_decide_eq_true a))
  · intro same
    have rev : I.le j i := of_decide_eq_true ((congrFun same i).trans (decide_eq_true (I.refl i)))
    exact ne (h.antisymm i j e rev)

theorem order (i j : I.Obj) (e : I.le i j) : i = j ∨ h.rank j < h.rank i := by
  by_cases eq : i = j
  · exact .inl eq
  exact .inr (h.strict e eq)

include h in
theorem ranks : ∃ (rank : I.Obj → Nat) (depth : Nat),
    (∀ i, rank i < depth) ∧ (∀ i j, I.le i j → i = j ∨ rank j < rank i) :=
  ⟨h.rank,h.depth,h.bound,h.order⟩

end FiniteOrder

/-! Each concrete slot diagram provides the cone extension property and
the finite order needed to index a bounded family of charts. -/

theorem horizontal_ranked (n : Nat) :
    Conical (horizontal n) ∧ Nonempty (FiniteOrder (horizontal n)) :=
  ⟨conical_of_contracts (horizontal_contract n),⟨horizontal_finite n⟩⟩

namespace Slots
variable {E E' : Type} {n : Nat}

theorem comparable_ranked (T : Slots E I) (R : E → E → Prop)
    (irr : ∀ x, ¬ R x x) (tr : ∀ x y z, R x y → R y z → R x z)
    (finite : Listed E) (pair : ∃ x y, R x y)
    (ord : FiniteOrder I) (slots : ∀ i, Listed (T.J i)) :
    Conical (T.diagram R).groth ∧ Nonempty (FiniteOrder (T.diagram R).groth) :=
  ⟨T.comparable_case R irr tr finite pair ord,⟨T.finite R finite ord slots⟩⟩

theorem horizontal_ranked (T : Slots E (horizontal n)) (R : E → E → Prop)
    (finite : Listed E) (slots : ∀ i, Listed (T.J i)) :
    Conical (T.diagram R).groth ∧ Nonempty (FiniteOrder (T.diagram R).groth) :=
  ⟨T.horizontal_case n R,⟨T.finite R finite (horizontal_finite n) slots⟩⟩

theorem iterated_ranked (T : Slots E I) (R : E → E → Prop)
    (finite : Listed E) (slots : ∀ i, Listed (T.J i))
    (U : Slots E' (T.diagram R).groth) (R' : E' → E' → Prop)
    (finite' : Listed E') (slots' : ∀ i, Listed (U.J i))
    (ord : FiniteOrder I) (lower : Contracts (flags (Subdivision.ideals R)) ∨ Contracts I) :
    Conical (U.diagram R').groth ∧ Nonempty (FiniteOrder (U.diagram R').groth) :=
  let mid := T.finite R finite ord slots
  ⟨T.flattened_case R U R' ord mid lower,⟨U.finite R' finite' mid slots'⟩⟩

theorem iterated_horizontal_ranked (T : Slots E (horizontal n)) (R : E → E → Prop)
    (finite : Listed E) (slots : ∀ i, Listed (T.J i))
    (U : Slots E' (T.diagram R).groth) (R' : E' → E' → Prop)
    (finite' : Listed E') (slots' : ∀ i, Listed (U.J i)) :
    Conical (U.diagram R').groth ∧ Nonempty (FiniteOrder (U.diagram R').groth) :=
  T.iterated_ranked R finite slots U R' finite' slots' (horizontal_finite n)
    (.inr (horizontal_contract n))

theorem iterated_comparable_ranked (T : Slots E I) (R : E → E → Prop)
    (irr : ∀ x, ¬ R x x) (tr : ∀ x y z, R x y → R y z → R x z)
    (finite : Listed E) (pair : ∃ x y, R x y)
    (ord : FiniteOrder I) (slots : ∀ i, Listed (T.J i))
    (U : Slots E' (T.diagram R).groth) (R' : E' → E' → Prop)
    (finite' : Listed E') (slots' : ∀ i, Listed (U.J i)) :
    Conical (U.diagram R').groth ∧ Nonempty (FiniteOrder (U.diagram R').groth) :=
  T.iterated_ranked R finite slots U R' finite' slots' ord
    (.inl (comparable irr tr finite pair))

end Slots
end WeakUnits.Join
