module
public import WeakUnits.CylinderTest

@[expose] public section

/-! # The two tests on monomorphisms coincide -/

namespace WeakUnits.Pasting
open Theta (times)
open Track PathObject
variable {K L X Y Z : Simp} {U V W : Sub K} {n m k : Nat}

theorem KanTest.vertical {a : Map X Y} (e : KanTest a)
    (i : ∀ n, Function.Injective (@a.app n)) : Theta.VerticalTest a :=
  vertical_of_pre (fun {_} t => KanFibration.of_equivalence (Functions.kan t i) (e t))

/-- In the injective model it suffices to test the usual mapping-space
weak equivalences among monomorphisms. -/
theorem injective_iff {C : Theta.Cat} (T : Theta.Pre C) :
    Theta.InjectiveFor WeakMap T ↔ Theta.InjectiveFibrant T := by
  constructor
  · intro h A B f i w
    exact h f i fun y => (weakMap_iff _).mpr (KanTest.of_extension (i y) (w y))
  intro h A B f i w
  exact h f i fun y => KanTest.vertical ((weakMap_iff _).mp (w y)) (i y)

end WeakUnits.Pasting
