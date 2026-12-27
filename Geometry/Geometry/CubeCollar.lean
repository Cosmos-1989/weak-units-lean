module
public import Mathlib.Topology.Homotopy.HomotopyGroup
public import Mathlib.Topology.Order.Lattice
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

/-! # A continuous collar for the boundary of a finite cube -/

namespace WeakUnits.Geometry.Based
open scoped unitInterval Topology.Homotopy
noncomputable section

variable {N : Type*} [Fintype N] [Nonempty N]

def clip (a : ℝ) : I := Set.projIcc 0 1 zero_le_one a

@[fun_prop] theorem continuous_clip : Continuous clip := continuous_projIcc (h := zero_le_one)

@[simp] theorem clip_coe (t : I) : clip (t : ℝ) = t := Set.projIcc_of_mem _ t.property

def gauge (x : I) : ℝ := max (1 - 4 * (x : ℝ)) (4 * (x : ℝ) - 3)

@[fun_prop] theorem continuous_gauge : Continuous gauge := by unfold gauge; fun_prop

theorem gauge_le (x : I) : gauge x ≤ 1 := by
  exact max_le (by linarith [x.property.1]) (by linarith [x.property.2])

theorem gauge_eq {x : I} (h : x = 0 ∨ x = 1) : gauge x = 1 := by
  rcases h with rfl|rfl <;> norm_num [gauge]

def stretch (t x : I) : I :=
  clip ((4 * (x : ℝ) - 1 + (t : ℝ)) / (2 + 2 * (t : ℝ)))

@[fun_prop] theorem continuous_stretch : Continuous (fun p : I × I => stretch p.1 p.2) := by
  apply continuous_clip.comp
  exact Continuous.div (by fun_prop) (by fun_prop)
    (fun x => ne_of_gt (by linarith [x.1.property.1]))

@[simp] theorem stretch_one (x : I) : stretch 1 x = x := by
  unfold stretch
  have e : ((4 * (x : ℝ) - 1 + (↑(1 : I) : ℝ)) / (2 + 2 * (↑(1 : I) : ℝ))) = x := by
    change (4 * (x : ℝ) - 1 + 1) / (2 + 2 * 1) = (x : ℝ)
    ring
  rw [e,clip_coe]

theorem stretch_wall {t x : I} (e : (t : ℝ) ≤ gauge x) :
    stretch t x = 0 ∨ stretch t x = 1 := by
  have h : (0 : ℝ) < 2 + 2 * (t : ℝ) := by linarith [t.property.1]
  rcases le_max_iff.mp e with a|a
  · left
    exact Set.projIcc_of_le_left zero_le_one ((div_le_iff₀ h).mpr (by linarith))
  right
  exact Set.projIcc_of_right_le zero_le_one ((le_div_iff₀ h).mpr (by linarith))

def height (x : N → I) : ℝ := Finset.univ.sup' Finset.univ_nonempty fun i => gauge (x i)

@[fun_prop] theorem continuous_height : Continuous (height (N := N)) :=
  Continuous.finset_sup'_apply (f := fun i (x : N → I) => gauge (x i))
    Finset.univ_nonempty fun _ _ => continuous_gauge.comp (continuous_apply _)

theorem height_boundary {x : N → I} (e : x ∈ Cube.boundary N) : height x = 1 := by
  obtain ⟨i,h⟩ := e
  refine le_antisymm (Finset.sup'_le _ _ fun j _ => gauge_le _) ?_
  exact (gauge_eq h).symm.trans_le
    (Finset.le_sup' (f := fun j => gauge (x j)) (Finset.mem_univ i))

def expand (t : I) (x : N → I) (i : N) := stretch t (x i)

omit [Fintype N] [Nonempty N] in
@[fun_prop] theorem continuous_expand :
    Continuous fun p : I × (N → I) => expand p.1 p.2 := by
  exact continuous_pi fun i => continuous_stretch.comp
    (continuous_fst.prodMk ((continuous_apply i).comp continuous_snd))

omit [Fintype N] [Nonempty N] in
@[simp] theorem expand_one (x : N → I) : expand 1 x = x := funext fun _ => stretch_one _

theorem expanded {t : I} {x : N → I} (e : (t : ℝ) ≤ height x) :
    expand t x ∈ Cube.boundary N := by
  obtain ⟨i,_,h⟩ := Finset.exists_mem_eq_sup' (Finset.univ_nonempty (α := N)) fun j => gauge (x j)
  exact ⟨i,stretch_wall (e.trans_eq h)⟩

end
end WeakUnits.Geometry.Based
