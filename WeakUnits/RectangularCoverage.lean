module
public import WeakUnits.ThreeLayerReadout
public import WeakUnits.RectangularGlobes
public import WeakUnits.FibreCoordinates

@[expose] public section

/-! # The two rectangular fibre tests in dimensions two and three -/
namespace WeakUnits.Theta.Positive.PureSite
open Site Strings Collapse Rect
open Pasting (Arrow Simp Map TrivialFibration KanObject HEquiv)
noncomputable section
variable {n : Nat} {x y z : (theta n).Obj}


namespace FixedCells
open Pasting.Coordinates (joint)
open Pasting.Arc (fibre Rel from_fibre)
variable {A B : Simp} {I : Type}

/-- Each component of the ordinary fixed-boundary fibre has a representative
    among the specified labels. -/
def Covers (p : Map A B) (z : B.obj 0) (l : I → A.obj 0) : Prop :=
  ∀ c : (fibre p z).toSimp.components,
    ∃ (i : I) (w : (fibre p z).toSimp.obj 0), w.val = l i ∧ (fibre p z).toSimp.cls w = c

theorem of_surjective {p : Map A B} {z : B.obj 0} {l : I → A.obj 0}
    (a : I → (fibre p z).toSimp.obj 0) (e : ∀ i, (a i).val = l i)
    (h : Function.Surjective (fun i => (fibre p z).toSimp.cls (a i))) : Covers p z l := by
  intro c
  obtain ⟨i,rfl⟩ := h c
  exact ⟨i,a i,e i,rfl⟩

theorem Covers.at_value {p : Map A B} {z : B.obj 0} {l : I → A.obj 0}
    (h : Covers p z l) (t : A.obj 0) (e : p.app t = z) : ∃ i, Rel p (l i) t := by
  let x : (fibre p z).toSimp.obj 0 := ⟨t,e.trans (B.constant_zero _).symm⟩
  obtain ⟨i,u,w,c⟩ := h ((fibre p z).toSimp.cls x)
  exact ⟨i,(congrArg (fun b => Rel p b t) w).mp (from_fibre c)⟩

variable (R : Pre (siteCat 4))
abbrev rect := (Augmented.forget R).pull (rectangles 4)
abbrev ends₂ := joint ((rect R).act (side₂ false) (allowed₂ _))
  ((rect R).act (side₂ true) (allowed₂ _))
abbrev ends₃ := joint ((rect R).act (side₃ false) (allowed₃ _))
  ((rect R).act (side₃ true) (allowed₃ _))

abbrev pair (r : Disks.Pair n) (Y : Pre (siteCat n)) :=
  joint (Y.act (Fold.face r false)) (Y.act (Fold.face r true))

end FixedCells

end
end WeakUnits.Theta.Positive.PureSite
