module
public import WeakUnits.RestrictGlobalChanges

@[expose] public section

/-! # Transport of inverse relative functors to homotopy invariant full subcategories -/
namespace WeakUnits.Theta.Direct.Grid.Global
open Ordinary (Relative RelFun Zigzag)
open Coreflection (full)
noncomputable section
variable {C D : Relative.{1,0}} {P : C.Obj → Prop} {Q : D.Obj → Prop}
variable {F G H : RelFun C D}

variable {R : RelFun D C}

theorem backwards (e : Global F R) (q : Stable (J := D) Q)
    (t : ∀ x, Q (F.obj x) ↔ P x) : Preserves Q P R :=
  fun y h => (t _).mp ((stable_along q e.counit y).mp h)

theorem forwards (F : RelFun C D) (t : ∀ x, Q (F.obj x) ↔ P x) :
    Preserves P Q F := fun x h => (t x).mpr h

theorem restrict_pair (e : Global F R) (p : Stable (J := C) P) (q : Stable (J := D) Q)
    (f : Preserves P Q F) (r : Preserves Q P R) :
    Global (restrict F f) (restrict R r) := by
  refine ⟨fun a => e.detects a,fun a => e.reflects a,?_,?_⟩
  · exact restrict_zigzag (P := P) p e.unit (fun _ h => h) (fun x h => r _ (f x h))
  · exact restrict_zigzag (P := Q) q e.counit (fun _ h => h) (fun y h => f _ (r y h))

theorem restrict_test (e : Global F R) (q : Stable (J := D) Q)
    (t : ∀ x, Q (F.obj x) ↔ P x) :
    Global (restrict F (forwards F t)) (restrict R (e.backwards q t)) := by
  apply e.restrict_pair _ q
  intro x y f h
  exact (t x).symm.trans ((q _ (F.weak f h)).trans (t y))

end
end WeakUnits.Theta.Direct.Grid.Global
