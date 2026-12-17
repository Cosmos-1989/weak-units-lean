module
public import WeakUnits.ProperParts

@[expose] public section

/-!
# The proper-part test with explicit vertical fibrancy

For the core and the union of proper parts the membership tests refer only
to maps of shapes. This avoids choosing active-inert factorizations in the
statement.
-/
namespace WeakUnits.Theta.Site
variable {C : Cat}

/-- Restriction along the inclusion in a vertical strong deformation retraction. -/
def along (T : Pre C) {Y W : Pasting.Simp} {V : Pasting.Sub Y} {B : Pasting.Sub W}
    {i : Pasting.Map Y W} (R : Pasting.Retract V B i) :
    NatMap (power T B) (power T V) where
  app z := Pasting.PartialMap.pull z i R.into
  natural _ _ := rfl

/-- The lifting property of an injectively fibrant target against all
vertical strong deformation retract inclusions and horizontal inclusions. -/
def LiftsRetracts (T : Pre C) : Prop :=
  ∀ {Y W : Pasting.Simp} {V : Pasting.Sub Y} {B : Pasting.Sub W}
    {i : Pasting.Map Y W} (R : Pasting.Retract V B i),
    ∀ {X : SetPre C} {A D : Part X} (h : Below A D), Lifts (along T R) h

theorem cylinders_of_retracts {T : Pre C} (h : LiftsRetracts T) : Cylinders T :=
  fun {_ U V} _ {_ _ _} j => h (Pasting.Cylinder.retract U V) j

end WeakUnits.Theta.Site

namespace WeakUnits.Theta.Support
open Site
variable {C : Cat}

/-- Lemma 5.1. For any nonglobe, the inclusion of all nonactive maps
into its representable passes every vertical lifting test into a fibrant
Segal object. The core consists of maps factoring through inert globes. -/
theorem proper_test (S : Support C) (T : Pre C) (fib : LiftsRetracts T)
    (loc : ∀ (z : C.Obj) (A : Part (yo (C := C) z)),
      (∀ {x : C.Obj} (f : C.hom x z), A.has f ↔
        ∃ (y : C.Obj) (a : C.hom x y) (b : C.hom y z), S.globe y ∧ S.inert b ∧ C.mul a b = f) →
          Exact T A (full _))
    (z : C.Obj) (ng : ¬ S.globe z) (J : Part (yo (C := C) z))
    (hj : ∀ {x : C.Obj} (f : C.hom x z), J.has f ↔ ¬ S.active f) :
    Exact T J (full _) := by
  have seg : S.Segal T := fun x => loc x (S.core x) (fun f => S.core_iff f)
  have e : J = S.proper z := Part.ext fun f => (hj f).trans (S.proper_iff f).symm
  rw [e]
  exact S.proper_parts (cylinders_of_retracts fib) seg ng

end WeakUnits.Theta.Support
