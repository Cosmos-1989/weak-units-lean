module
public import WeakUnits.NewCoordinates

@[expose] public section

/-! # Normalizing an entire restriction and a distinguished new object -/

namespace WeakUnits.Theta.Literal
open Site
noncomputable section
variable {C D : Cat} {X Y Z : SetPre C} {B : SetPre D}

variable (F : Fun D C) (e : SetIso B (X.pull F)) (z : C.Obj) (c : Entry (X.obj z))

def extend : Table X := by
  classical
  exact fun x =>
    if h : ∃ y, F.obj y = x then
      h.choose_spec ▸ ofIso e h.choose
    else if b : z = x then b ▸ c
    else unchanged _

theorem oldEntry (inj : Function.Injective F.obj) (y : D.Obj) :
    extend F e z c (F.obj y) = ofIso e y := by
  classical
  unfold extend
  have h : ∃ u, F.obj u = F.obj y := ⟨y,rfl⟩
  rw [dite_eq_left h]
  exact (show ∀ (u : D.Obj) (p : F.obj u = F.obj y),
    (p ▸ ofIso e u : Entry (X.obj (F.obj y))) = ofIso e y from by
      intro u p
      obtain rfl := inj p
      rfl) _ _

theorem newEntry (fresh : ∀ y, F.obj y ≠ z) : extend F e z c z = c := by
  classical
  unfold extend
  rw [dite_eq_right (show ¬ ∃ y, F.obj y = z from fun ⟨y,h⟩ => fresh y h),dite_eq_left rfl]

theorem exact_below (inj : Function.Injective F.obj) :
    (rename (extend F e z c)).pull F = B := by
  let r : Table (X.pull F) := fun y => extend F e z c (F.obj y)
  have d : r = ofIso e := funext (oldEntry F e z c inj)
  exact (congrArg rename d).trans (rename_iso e)

end
end WeakUnits.Theta.Literal
