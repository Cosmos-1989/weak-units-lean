module
public import Geometry.AlternatingUnion
public import Mathlib.AlgebraicTopology.SimplicialSet.NerveCodiscrete
public import Mathlib.AlgebraicTopology.SimplicialSet.CoherentIso
public import Mathlib.AlgebraicTopology.Quasicategory.Nerve

@[expose] public section

/-! # Identifying the alternating interval with Mathlib's coherent isomorphism -/

namespace WeakUnits.Geometry.Joyal
open CategoryTheory Opposite SSet Limits
open scoped Simplicial
noncomputable section
universe u
variable {X Y Z W : SSet.{u}} {m n : ℕ} {p : X ⟶ Y} {i : Fin (n + 2)}

open SimplicialHo (interval arc bitIso bit)
open Alternating (zig)

def colors (n : ℕ) : (Fin (n+1) → ULift.{u} Bool) ≃
    ULift.{u} (Fin (n+1) → Fin 2) where
  toFun v := ⟨fun i => if (v i).down then 1 else 0⟩
  invFun w := fun i => ⟨decide (w.down i = 1)⟩
  left_inv v := by
    funext i
    apply ULift.ext
    change decide ((if (v i).down then (1 : Fin 2) else 0) = 1) = (v i).down
    cases (v i).down <;> rfl
  right_inv w := by
    apply ULift.ext
    funext i
    change (if decide (w.down i = 1) then (1 : Fin 2) else 0) = w.down i
    generalize w.down i = j
    fin_cases j <;> rfl

def walking : coherentIso.{u} ≅ interval.{u} :=
  NatIso.ofComponents (fun a => (Codiscrete.equivFun.trans (colors a.unop.len)).toIso)
    (by intro a b f; apply ConcreteCategory.hom_ext; intro; rfl)

theorem on_edge :
    walking.{u}.hom.app _ coherentIso.hom.edge = zig 1 := by
  apply ULift.ext
  funext i
  fin_cases i <;> rfl

theorem arc_zig : (arc.{u} 0 1).edge = zig 1 := by
  apply ULift.ext
  funext i
  fin_cases i <;> rfl

theorem from_edge : walking.{u}.inv.app _ (zig 1) = coherentIso.hom.edge := by
  rw [← on_edge]
  exact ConcreteCategory.congr_hom (NatTrans.congr_app walking.hom_inv_id _) _

theorem interval_quasi : Quasicategory interval.{u} := by
  constructor
  intro n i f h₀ hₙ
  obtain ⟨g,h⟩ := Quasicategory.hornFilling' (f ≫ walking.inv) h₀ hₙ
  exact ⟨g ≫ walking.hom,by rw [← Category.assoc,← h,Category.assoc,
    Iso.inv_hom_id,Category.comp_id]⟩

end
end WeakUnits.Geometry.Joyal
