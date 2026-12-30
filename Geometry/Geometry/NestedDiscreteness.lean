module
public import Geometry.NestedTamsamani

@[expose] public section

/-! # The zero row is isomorphic to a constant set diagram -/
namespace WeakUnits.Geometry.Multi.Iteration
open CategoryTheory Opposite
open scoped Simplicial CategoryTheory.Prod
open Tamsamani Tamsamani.Recursive Tamsamani.Recursive.Essential
noncomputable section
variable {n m : ℕ}
open Tamsamani.Transfer
variable {A B : Rows (n+1)}

variable (L : Rows n)

abbrev vertices := L.obj (op (zero n))

def collapse : (Functor.const (Axis n)ᵒᵖ).obj (vertices L) ⟶ L where
  app p := L.map (Quiver.Hom.op (Op.drop (n := n) p.unop))
  naturality := by
    intro p q f
    erw [Functor.const_obj_map,Category.id_comp,← L.map_comp]
    exact congrArg L.map (congrArg Quiver.Hom.op (Op.comp_drop (n := n) f.unop).symm)

theorem iso_iff : Discrete L ↔ IsIso (collapse L) := by
  constructor
  · intro d
    have : ∀ p, IsIso ((collapse L).app p) := fun p => (isIso_iff_bijective _).mpr (d p.unop)
    exact NatIso.isIso_of_isIso_app _
  intro e p
  exact (isIso_iff_bijective ((collapse L).app (op p))).mp (by infer_instance)

theorem constant_iff :
    Discrete L ↔ ∃ O : Type, Nonempty ((Functor.const (Axis n)ᵒᵖ).obj O ≅ L) := by
  constructor
  · intro d
    have := (iso_iff L).mp d
    exact ⟨_,⟨asIso (collapse L)⟩⟩
  rintro ⟨O,⟨e⟩⟩ p
  apply (isIso_iff_bijective _).mp
  let f : op (show Axis n from zero n) ⟶ op p := Quiver.Hom.op (Op.drop (n := n) p)
  change IsIso (L.map f)
  have t := e.hom.naturality f
  erw [Functor.const_obj_map,Category.id_comp] at t
  have k : L.map f = (e.app (op (zero n))).inv ≫ (e.app (op p)).hom := by
    exact (Iso.eq_inv_comp (e.app (op (zero n)))).mpr t.symm
  rw [k]
  infer_instance

theorem criterion (U : Nested n) :
    GoodRows n U ↔
      (∃ O : Type, Nonempty ((Functor.const (Axis n)ᵒᵖ).obj O ≅ (U.obj (op ⦋0⦌)).obj)) ∧
      ∀ h : Inner ((assemble n).obj U), ∀ m : ℕ, maps n (h.comparison m) := by
  rw [← constant_iff,← unfold_level]
  constructor
  · rintro ⟨h,v⟩
    exact ⟨h.zero,fun _ => v⟩
  rintro ⟨z,v⟩
  exact ⟨⟨z,admissible_levels U⟩,v _⟩

end
end WeakUnits.Geometry.Multi.Iteration
