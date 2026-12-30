module
public import Geometry.StrictRowFunctoriality
public import WeakUnits.EnrichedRoundtrip

@[expose] public section

/-! # Restriction is a bijection on strict functors preserving weak units -/
namespace WeakUnits.Geometry.GlobularHoms
open CategoryTheory StrictProducts Cells.Native
open Cells.Native.Globular (Model Arrow)
open ModelFor.Horizontal (root)
open ModelFor.Enriched (restrict lift)
noncomputable section
variable {n : ℕ} {A : Cells.Layer (Cells.initial (n+1))} {W : Tower (n+1) A.next n}
    {B : Cells.Layer (Cells.initial (n+1))} {V : Tower (n+1) B.next n}
    {h : 0 < n+1} (r : (Tower.step h A W).Recursive) (s : (Tower.step h B V).Recursive)
def functorEquiv : ((⟨root r⟩ : Source (n+1)) ⟶ ⟨root s⟩) ≃ ModelFor.Enriched.Functor r s where
  toFun := ModelFor.Enriched.restrict r s
  invFun := ModelFor.Enriched.lift
  left_inv := ModelFor.Enriched.lift_restrict r s
  right_inv := ModelFor.Enriched.restrict_lift r s

open GlobularRows.Action (image onHom)
variable (u : (⟨root r⟩ : Source (n+1)) ⟶ ⟨root s⟩)
theorem on_objects : (functorEquiv r s u).obj = image r s u := rfl

theorem on_homs (x y : A.X PUnit.unit) :
    (functorEquiv r s u).arr x y = onHom r x y s u := rfl

theorem unique_lift (F : ModelFor.Enriched.Functor r s) :
    ∃! u, functorEquiv r s u = F :=
  ⟨_,(functorEquiv r s).apply_symm_apply F,fun _ e =>
    (functorEquiv r s).injective (e.trans ((functorEquiv r s).apply_symm_apply F).symm)⟩

end
end WeakUnits.Geometry.GlobularHoms
