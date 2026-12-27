module
public import Geometry.CubeCollar

@[expose] public section

/-! # Moving the base of a cube along a specified path -/

namespace WeakUnits.Geometry.Based
open scoped unitInterval Topology.Homotopy
noncomputable section

variable {N : Type*} [Fintype N] [Nonempty N]

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {x y : X}

open unitInterval

@[simp] theorem clip_zero : clip 0 = 0 := clip_coe 0
@[simp] theorem clip_one : clip 1 = 1 := clip_coe 1

/-- On the inner cube use the original loop. Outside it follow the path
from the old basepoint to the point prescribed at the outer boundary. -/
def deform (γ : Path x y) (p : Ω^ N X x) : C(I × (N → I),X) where
  toFun z := if height z.2 ≤ (z.1 : ℝ) then p (expand z.1 z.2)
    else γ (clip (height z.2 - (z.1 : ℝ)))
  continuous_toFun := by
    apply Continuous.if_le
    · exact p.val.continuous.comp continuous_expand
    · fun_prop
    · fun_prop
    · fun_prop
    intro z h
    change p.val (expand z.1 z.2) = _
    rw [p.property _ (expanded h.ge),h,sub_self]
    rw [clip_zero,γ.source]

theorem deform_one (γ : Path x y) (p : Ω^ N X x) (a : N → I) :
    deform γ p (1,a) = p a := by
  have h : height a ≤ (↑(1 : I) : ℝ) :=
    Finset.sup'_le _ _ fun _ _ => gauge_le _
  change (if height a ≤ (↑(1 : I) : ℝ) then p (expand 1 a) else _) = p a
  rw [ite_eq_left h,expand_one]

theorem deform_wall (γ : Path x y) (p : Ω^ N X x) (t : I) {a : N → I}
    (ha : a ∈ Cube.boundary N) : deform γ p (t,a) = γ (σ t) := by
  change (if height a ≤ (t : ℝ) then p (expand t a) else γ (clip (height a - t))) = _
  rw [height_boundary ha]
  split
  · rename_i e
    have ht : t = 1 := Subtype.ext (le_antisymm t.property.2 e)
    subst t
    rw [expand_one,symm_one]
    exact (p.property a ha).trans γ.source.symm
  exact congrArg γ (clip_coe (σ t))

def carry (γ : Path x y) (p : Ω^ N X x) : Ω^ N X y :=
  ⟨⟨fun a => deform γ p (0,a), (deform γ p).continuous.comp
    (continuous_const.prodMk continuous_id)⟩,
    fun a ha => by
      change deform γ p (0,a) = y
      rw [deform_wall γ p 0 ha,symm_zero,γ.target]⟩

theorem carry_formula (γ : Path x y) (p : Ω^ N X x) (a : N → I) :
    carry γ p a = if height a ≤ 0 then p (expand 0 a) else γ (clip (height a)) := by
  change (if height a ≤ 0 then p (expand 0 a) else γ (clip (height a - 0))) = _
  rw [sub_zero]

end
end WeakUnits.Geometry.Based
