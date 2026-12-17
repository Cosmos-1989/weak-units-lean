module
public import WeakUnits.SpatialOrigin

@[expose] public section

/-! # Proper subdivisions of a spatial arrow, including the flattened case -/
namespace WeakUnits.Rewriting
open Interval Stack Strict3 Cube Join CutMaps
variable {P : Rules} {Z : Three P} {a : Cell3 Z}

theorem flatten_nonzero (h : a.count ≠ 0) (d : a.Discrete) : (flatten ⟨a,d⟩).count ≠ 0 := by
  intro k
  have e : (raiseHom Z).app (flatten ⟨a,d⟩) = a := congrArg Subtype.val (raise_flatten ⟨a,d⟩)
  have eq := (Cell.zero_iff _).mp k
  rw [eq] at e
  have g := ((raiseHom Z).unit (flatten ⟨a,d⟩).src).symm.trans e
  exact h (by rw [← g]; rfl)

theorem flatten_nongenerator (h : a.count ≠ 0) (d : a.Discrete)
    (k : ∀ z, a ≠ Cell3.single (atom Z z)) :
    ∀ b, flatten ⟨a,d⟩ ≠ Cell.box Z.enlarged b := by
  rintro (z|i) e
  · exact k z ((congrArg Subtype.val (raise_flatten ⟨a,d⟩)).symm.trans
      ((congrArg (fun t => (raiseArrow (Z := Z) t).val) e).trans (raise_new Z z)))
  have f : (ordinary P Z.shape).fill.act (Cell.box P i) =
      Cell.box Z.enlarged (.inr i) := Fill.box _ _
  have g := (congrArg Subtype.val (raise_flatten ⟨a,d⟩)).symm.trans
    ((congrArg (fun t => (raiseArrow (Z := Z) t).val) (e.trans f.symm)).trans
      (raise_old Z (Cell.box P i)))
  exact h (congrArg Cell3.count g)

theorem spatial_cones (h : a.count ≠ 0) (k : ∀ z, a ≠ Cell3.single (atom Z z)) :
    Conical (Presentation.all (strict Z) a).rest := by
  intro X K V kan
  apply (spaceGrothendieck a).rest.conical _ kan
  have b := space_base_finite a
  have j : ∀ x : SpaceBase a, Listed (Place x.shape) := fun x => place_listed x.shape
  intro X₁ K₁ V₁ kan₁
  by_cases t : ∃ i j, (spaceBook Z).R a i j
  · exact ((spaceAssembly a).comparable (spaceOrigin h) b j t).1 kan₁
  have d := (spaceDiscrete a).mpr (fun i j e => t ⟨i,j,e⟩)
  have v := (plane_cones (flatten_nonzero h d) (flatten_nongenerator h d k)).2
  have g := Joins.of_iso (SpaceBase.correspondence d).symm.rest v
  exact (spaceOrigin h).over_join ((spaceBook Z).listed a) b j g kan₁

end WeakUnits.Rewriting
