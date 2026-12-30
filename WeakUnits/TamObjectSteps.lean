module
public import WeakUnits.TamRecCriterion

@[expose] public section

/-! # Uniform inverse triangles for a family of object equivalences -/
namespace WeakUnits.Tamsamani.Recursive.Essential.SmallProducts
open Transfer
universe u
variable {n m : Nat} {I : Type u} {A B : I → Space.{u} n}
    {U : I → Space.{u} (n+1)}

/-- In a recursive model the equivalence relation needs only one
pair of inverse triangles. This supplies a uniform length, even
when the index set has no finite enumeration. -/
theorem one_step {X : Space.{u} (n+1)} (a : T X) (x y : Obj X) :
    Eqv X x y ↔ Step Eqv X x y := by
  refine ⟨fun h => ?_,fun h => .step h⟩
  obtain ⟨e⟩ := (isomorphic a x y).mp h
  exact step_iso (reflected n) a e

theorem endpoints (x y : Obj (product U)) (i : I) :
    tupleAt (pair (product U) x y) i = pair (U i) (x i) (y i) :=
  pair_ext rfl rfl

def coordinate (x y : Obj (product U)) (i : I) :
    Space n := fibre (U i) (tupleAt (pair (product U) x y) i)

theorem coordinate_valid (h : ∀ i, T (U i)) (x y : Obj (product U)) (i : I) :
    T (coordinate x y i) := fibre_T (h i) _

theorem restrict_relation (x y : Obj (product U)) (a b : Cell (product U) 1)
    (i : I) (e : Related Eqv (x i) (y i) (a i) (b i)) :
    ∃ v w : Obj (coordinate x y i), v.val = a i ∧ w.val = b i ∧
      Eqv (coordinate x y i) v w := by
  unfold coordinate
  rw [endpoints]
  exact e

end WeakUnits.Tamsamani.Recursive.Essential.SmallProducts
