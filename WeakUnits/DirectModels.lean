module
public import WeakUnits.DirectHoms

@[expose] public section

/-! # A full relative category of n-fold Segal spaces defined on the product of simplex categories -/

namespace WeakUnits.Theta.Positive.Rect.Direct
open Pasting (Arrow Simp Map HEquiv WeakMap StringDiagram)
open Multi
variable {C : Cat} {x y : C.Obj} {a m n : Nat} {Y : Pre (delta C)}
noncomputable section

open Ordinary (Relative)

def category (P : Pre C → Prop) : Relative.{1,0} where
  Obj := {X : Pre C // P X}
  Hom X Y := Transform X.val Y.val
  one _ := Transform.id _
  mul f g := f.thenMap g
  left _ := rfl
  right _ := rfl
  assoc _ _ _ := rfl
  weak f := ∀ t, WeakMap (f.val t)

/-- All transformations between the specified diagrams, with pointwise
weak equivalences of simplicial sets. -/
def models (n : Nat) :=
  category (C := product n) fun U => Iterated n U ∧ TopDiscrete n U

theorem category_eq {P : Pre C → Prop}
    (k : ∀ X, P X → InjectiveFibrant X) : category P = diagrams P := by
  have eq : @(category P).weak = @(diagrams P).weak := by
    funext X Y f
    refine propext (forall_congr' (fun t => Pasting.weakMap_detect
      ((Pasting.cylinder_iff _).mpr (Site.object_kan (k _ X.property) t))
      ((Pasting.cylinder_iff _).mpr (Site.object_kan (k _ Y.property) t))))
  exact congrArg (Relative.mk (category P).toCategory) eq

theorem models_eq (n : Nat) : models n = (truncated n).target := by
  have p : (fun U => Iterated n U ∧ TopDiscrete n U) = (truncated n).member := by
    funext U
    apply propext
    rw [truncated_iff,iterated_iff]
    exact ⟨fun ⟨h,t⟩ => ⟨h,(topDiscrete_iff h).mp t⟩,
      fun ⟨h,t⟩ => ⟨h,(topDiscrete_iff h).mpr t⟩⟩
  unfold models
  rw [p]
  exact category_eq fun _ h => h.1.injective

end
end WeakUnits.Theta.Positive.Rect.Direct
