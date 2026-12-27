module
public import Geometry.MoveBasepoint

@[expose] public section

/-! # Basepoint transport respects relative homotopy classes -/

namespace WeakUnits.Geometry.Based
open scoped unitInterval Topology.Homotopy
noncomputable section

variable {N : Type*} [Fintype N] [Nonempty N]

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {x y : X}

open unitInterval

theorem compatible (γ : Path x y) {p q : Ω^ N X x} (h : GenLoop.Homotopic p q) :
    GenLoop.Homotopic (carry γ p) (carry γ q) := by
  obtain ⟨F⟩ := h
  let g := fun z : I × (N → I) =>
    if height z.2 ≤ 0 then F (z.1,expand 0 z.2) else γ (clip (height z.2))
  have hc : Continuous g := by
    apply Continuous.if_le
    · exact F.continuous.comp
        (continuous_fst.prodMk (continuous_expand.comp (continuous_const.prodMk continuous_snd)))
    · fun_prop
    · fun_prop
    · exact continuous_const
    intro z e
    have d : expand 0 z.2 ∈ Cube.boundary N := expanded e.ge
    rw [F.eq_fst _ d,p.property _ d,e,clip_zero,γ.source]
  refine ⟨⟨⟨⟨g,hc⟩,?_,?_⟩,?_⟩⟩
  · intro a
    change g (0,a) = carry γ p a
    simp only [g,F.apply_zero,carry_formula]
    rfl
  · intro a
    change g (1,a) = carry γ q a
    simp only [g,F.apply_one,carry_formula]
    rfl
  intro t a ha
  change g (t,a) = (carry γ p).val a
  rw [(carry γ p).property a ha]
  simp [g,height_boundary ha,γ.target]

def transport (N : Type*) [Fintype N] [Nonempty N] (γ : Path x y) :
    HomotopyGroup N X x → HomotopyGroup N X y :=
  Quotient.map (carry γ) (fun _ _ h => compatible γ h)


theorem height_le (a : N → I) : height a ≤ 1 :=
  Finset.sup'_le _ _ fun _ _ => gauge_le _

/-- A freely moving homotopy of cubes with prescribed boundary path
identifies the transported source class with the final class. -/
theorem straight {p : Ω^ N X x} {q : Ω^ N X y} (γ : Path x y)
    (F : C(I × (N → I),X))
    (h₀ : ∀ a, F (0,a) = p a) (h₁ : ∀ a, F (1,a) = q a)
    (h : ∀ t a, a ∈ Cube.boundary N → F (t,a) = γ t) :
    GenLoop.Homotopic (carry γ p) q := by
  let g (z : I × (N → I)) := F (clip (max (z.1 : ℝ) (height z.2)),expand z.1 z.2)
  have c : Continuous g := by
    exact F.continuous.comp (Continuous.prodMk (by fun_prop) continuous_expand)
  refine ⟨⟨⟨⟨g,c⟩,?_,?_⟩,?_⟩⟩
  · intro a
    change F (clip (max 0 (height a)),expand 0 a) = carry γ p a
    rw [carry_formula]
    split
    · rename_i e
      rw [max_eq_left e,clip_zero,h₀]
    rename_i e
    have u : (↑(0 : I) : ℝ) ≤ height a := (lt_of_not_ge e).le
    rw [max_eq_right (show (0 : ℝ) ≤ height a from u),h _ _ (expanded u)]
  · intro a
    change F (clip (max 1 (height a)),expand 1 a) = q a
    rw [max_eq_left (height_le a),expand_one,clip_one,h₁]
  intro t a ha
  change F (clip (max (t : ℝ) (height a)),expand t a) = (carry γ p).val a
  have e : (t : ℝ) ≤ height a := by rw [height_boundary ha]; exact t.property.2
  rw [max_eq_right e,height_boundary ha,clip_one,h 1 _ (expanded e),γ.target,
    (carry γ p).property _ ha]

theorem returns (γ : Path x y) (p : Ω^ N X x) :
    GenLoop.Homotopic (carry γ.symm (carry γ p)) p :=
  straight γ.symm (deform γ p) (fun _ => rfl) (deform_one γ p)
    (fun t _ e => deform_wall γ p t e)

def baseChange (N : Type*) [Fintype N] [Nonempty N] (γ : Path x y) :
    HomotopyGroup N X x ≃ HomotopyGroup N X y where
  toFun := transport N γ
  invFun := transport N γ.symm
  left_inv := by
    intro z
    induction z using Quotient.inductionOn with
    | _ p => exact Quotient.sound (returns γ p)
  right_inv := by
    intro z
    induction z using Quotient.inductionOn with
    | _ p =>
      have k := returns γ.symm p
      rw [Path.symm_symm] at k
      exact Quotient.sound k

end
end WeakUnits.Geometry.Based
