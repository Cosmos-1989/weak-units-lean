module
public import Geometry.SimplicialLayers

@[expose] public section

/-! # The strict coordinate isomorphism and discreteness of degree zero -/
namespace WeakUnits.Geometry.Multi.Iteration
open CategoryTheory Opposite
open scoped Simplicial CategoryTheory.Prod
open Tamsamani Tamsamani.Recursive Tamsamani.Recursive.Essential
noncomputable section
variable {n m : ℕ}

def reorder (n : ℕ) : IsoCat (Index n ⥤ Type) (Rows (n+1)) where
  functor := (Functor.whiskeringLeft _ _ _).obj (separate n)
  inverse := (Functor.whiskeringLeft _ _ _).obj (bundle n)
  unit_eq := congrArg (fun F => (Functor.whiskeringLeft _ _ (Type 0)).obj F) (apart n).symm
  counit_eq := rfl

def curried (n : ℕ) : IsoCat (Outer n) (Index n ⥤ Type) :=
  let unc : Outer n ⥤ (Index n ⥤ Type) := Functor.uncurry
  letI : unc.IsIso := { bijective_obj := Functor.curryingEquiv.bijective }
  unc.asIsomorphism

def regroup (n : ℕ) : IsoCat (Outer n) (Rows (n+1)) :=
  (curried n).trans (reorder n)

theorem forward (n : ℕ) : (regroup n).functor = flatten n := rfl

theorem row (U : Outer n) (m : ℕ) :
    layer (expand ((flatten n).obj U)) m = expand (U.obj (op ⦋m⦌)) := by
  rw [← layer_at,layers_flatten]

def Discrete (A : Rows n) : Prop :=
  ∀ p : Axis n, Function.Bijective
    (A.map (Quiver.Hom.op (Op.drop (n := n) p)) :
      A.obj (op (zero n)) → A.obj (op p))

theorem constant_map (X : Rows (n+1)) (p : Axis n) (k : ℕ) :
    constantAt (expand X) p k = fun x =>
      (((layers n).obj X).obj (op ⦋0⦌)).map (Quiver.Hom.op (Op.drop (n := n) p)) x := by
  change (fun x => X.map (Quiver.Hom.op
    (show Op (cons 0 p) (zero (n+1)) from (Delta.drop 0,Op.drop p))) x) = _
  rw [← Delta.to_zero (Delta.ident 0)]
  rfl

theorem discrete (X : Rows (n+1)) (g : Globular (expand X)) :
    Discrete (((layers n).obj X).obj (op ⦋0⦌)) :=
  fun p => by
    have u := outer_discrete g p 0
    erw [constant_map X p 0] at u
    exact u

theorem globular_of_rows (X : Rows (n+1))
    (v : Discrete (((layers n).obj X).obj (op ⦋0⦌)))
    (u : ∀ m : ℕ, admissible n (((layers n).obj X).obj (op ⦋m⦌))) :
    Globular (expand X) := by
  apply (zero_layers (expand X)).mp
  rw [ZeroLayers]
  refine ⟨fun p k => ?_,fun m => (zero_layers _).mpr ?_⟩
  · erw [constant_map X p k]
    exact (v p).2
  rw [← layer_at]
  exact Essential.globular ((tuples_iff _).mp (u m))

end
end WeakUnits.Geometry.Multi.Iteration
