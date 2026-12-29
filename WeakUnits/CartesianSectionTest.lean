module
public import WeakUnits.FunctionCornerLift

@[expose] public section

/-! # A lifting criterion for locally constant families indexed by simplices -/
namespace WeakUnits.Theta.Bisimplex
open Site Pasting
noncomputable section
namespace Total
variable {a b c k l m n : Nat} {X Y Z : Pre delta} {A B E K L S : Simp}

def comparison (q : Transform X Y) (u : Arrow m n) :=
  Fork.pair (f := q.val m) (g := Y.act u) (X.act u) (q.val n) (q.natural u)

/-- Over a simplex of the base, evaluating on any one vertex is a
trivial fibration, also when the base simplex varies. -/
def Cartesian (q : Transform X Y) :=
  ∀ n (j : Fin (n+1)), TrivialFibration (comparison q (Arrow.pick j))

theorem vertex_mono (j : Fin (n+1)) (m) :
    Function.Injective (@(simplexMap (Arrow.pick j)).app m) := by
  intro u v _
  exact Arrow.ext fun i h => (Nat.eq_zero_of_le_zero (u.bound i h)).trans
    (Nat.eq_zero_of_le_zero (v.bound i h)).symm

theorem vertex_equiv (j : Fin (n+1)) : HEquiv (simplexMap (Arrow.pick j)) := by
  let f := simplexMap (Arrow.drop n)
  let a : Map (simplex n) (simplex n) :=
    ⟨fun u => Horn.minimum u j.val,fun _ _ => rfl⟩
  have h : Homotopy a (f.thenMap (simplexMap (Arrow.pick j))) :=
    ⟨fun u t => Horn.retract u t (Nat.le_of_lt_succ j.isLt),fun _ _ _ => rfl,
      fun _ => rfl,fun _ => rfl⟩
  have k : Homotopy a (identity (simplex n)) :=
    ⟨fun u t => Horn.restore u t j.val,fun _ _ _ => rfl,fun _ => rfl,fun _ => rfl⟩
  exact ⟨f,.of_eq (Map.ext fun u => Arrow.ext fun i h =>
    (Nat.eq_zero_of_le_zero (u.bound i h)).symm),.trans (.symm (.step h)) (.step k)⟩

theorem vertex_test (j : Fin (n+1)) : VerticalTest (simplexMap (Arrow.pick j)) :=
  (vertex_equiv j).vertical (vertex_mono j)

end Total
end
end WeakUnits.Theta.Bisimplex
