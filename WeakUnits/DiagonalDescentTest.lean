module
public import WeakUnits.ConstantDiagonal
public import WeakUnits.DiagonalTest

@[expose] public section

/-! # Mapping out of a homotopically constant bisimplicial set -/
namespace WeakUnits.Theta
open Site

open Pasting
namespace Bisimplex
variable {a b c k l m n : Nat}

variable {X Y Z : Pre delta}

namespace Constant
open Skeleta (sk Onto)
open Track (line mono frame along cylinder)
open Cylinder (const)
noncomputable section

open Positive
def constantPre (Z : Simp) : Pre base :=
  ⟨fun _ => Z,fun _ => identity _,fun _ => rfl,fun _ _ _ => rfl⟩

def mapping (X : Pre base) (Z : Simp) :
    SimpIso (X.maps (constantPre Z)) (functions (X.obj ()) Z) where
  to := ⟨fun t => t.val (),fun _ _ => rfl⟩
  inv := ⟨fun t => ⟨fun _ => t,fun _ x => congrArg t.app (Prod.ext (X.ident x.1) rfl)⟩,
    fun _ _ => rfl⟩
  left _ := Transform.ext fun _ _ _ => rfl
  right _ := rfl

theorem intoKan (h : ∀ m, TrivialFibration (initial X m)) {Z : Simp} (k : KanObject Z) :
    TrivialFibration (Functions.pre (embed X) Z) := by
  let A := (single X).layer 0
  let B := (single X).diagonal
  let f : Transform A B := (single X).includeZero
  have a : InjectiveFibrant (constantPre Z) := point_injective k
  have m : SmallObject.Mono f := by
    intro x n s t e
    exact (start (X := X) (m := n) s).symm.trans
      ((congrArg (initial X n).app e).trans (start _))
  have d : HEquiv (f.into (constantPre Z)) :=
    (single X).include_equiv a (fun i => Entire.into_equiv
      (fun _ => inclusion h (Nat.zero_lt_succ i)) a)
  have w : TrivialFibration (f.into (constantPre Z)) :=
    KanFibration.of_equivalence (Entire.kan m a) d
  intro K U V u
  exact TrivialFibration.seq (TrivialFibration.seq (mapping B Z).symm.trivial w)
    (mapping A Z).trivial u

end
end Constant

/-- Every map on the zero column into a Kan complex extends over the
diagonal, with the full lifting property, when every initial evaluation
is a trivial fibration. The diagram need not be injectively fibrant. -/
theorem diagonal_descent (X : Pre delta)
    (h : ∀ m : Nat, TrivialFibration (X.act (Arrow.pick (n := m) 0)))
    (i : Map (X.obj 0) (diag X))
    (e : ∀ {n} (x : (X.obj 0).obj n), i.app x = (X.act (Arrow.drop n)).app x)
    (Z : Simp) (l : Tests Z) : TrivialFibration (Functions.pre i Z) := by
  have r : i = Constant.embed X := Map.ext e
  subst i
  intro K U V u
  exact Constant.intoKan h ((Horn.object_test Z).mpr l) u

end Bisimplex
end WeakUnits.Theta
