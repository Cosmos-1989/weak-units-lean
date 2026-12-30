module
public import WeakUnits.StringCoarsening

@[expose] public section

/-! # Separating repeated labels preserves and reflects every refinement -/
namespace WeakUnits.Cells.Plane.Tiling
open Native Band Panel
variable {O : Type} {U : Layer (objects O).next} {G K : U.Ends → Type}
    {x y z : Tile G} {r : Tile K} {n : Nat} {f : Subst G K}
noncomputable section
open Wiring.Address Paths

def Names (D : Widths U) (x : Tile G) (y : Tile K) (t : ∀ w, K w → G w) :=
  let p := Subst.rename t
  p.act y = x ∧ Simple y ∧ (Weight.all K).count y = (Weight.all G).count x ∧
  number D y = number D x ∧ Function.Injective (replace p (x := y)) ∧
    Function.Surjective (replace p (x := y)) ∧
    ∀ a b : StringOf y, ColumnRefines (replace p a) (replace p b) ↔ ColumnRefines a b

theorem naming (D : Widths U) (x : Tile G) :
    ∃ (K : U.Ends → Type) (t : ∀ w, K w → G w) (y : Tile K), Names D x y t := by
  obtain ⟨h,v⟩ := lift_strings (projection D G).lifts (visible D x)
  refine ⟨Tagged G,fun _ t => t.1,label D x,forget D x,simple_named (distinct D x),?_,?_,
    h,v,reflects h⟩
  · rw [Weight.total,Weight.total]
    exact (area_erase _).symm.trans (congrArg area (forget D _))
  · exact (branches_erase D _).symm.trans (congrArg (number D) (forget D _))

end
end WeakUnits.Cells.Plane.Tiling
