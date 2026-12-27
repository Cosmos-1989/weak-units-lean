module
public import Geometry.DiagonalHorns

@[expose] public section

/-! # The union of the consecutive edges is inner anodyne -/

namespace WeakUnits.Geometry.Rectangular
open CategoryTheory Opposite Tamsamani
open scoped Simplicial
noncomputable section
universe u v
open Rezk.Kan hiding cut
open Tamsamani.Transfer (Part)
open Large (simplex delta encode decode)
open Joyal (IsoEdge isoEdge_id)
open Joyal.Alternating (cut cut_id cut_comp cut_map)
open MonoidalCategory MonoidalClosed
variable {m n k l r : ℕ}

variable {A B C : Space.{0} 1} {X Y Z : SSet.{1}} {p : X ⟶ Y}
open Rezk.Kan.CSS (row spine walking origin)
open Rezk.Kan.MG.Inner (horn)

/-- All simplices contained in a vertex or a pair of consecutive vertices. -/
def successive (n : ℕ) : (Δ[n] : SSet.{1}).Subcomplex where
  obj _ := {x | ∀ i j, ((decode x).app i).val ≤ ((decode x).app j).val + 1}
  map d _ h i j := h (d.unop.toOrderHom i) (d.unop.toOrderHom j)

def spineIso (n : ℕ) : diag (spine n).obj ≅ (successive n : SSet) where
  hom := {
    app _ := ↾fun x => ⟨encode x.down.val,x.down.property⟩
    naturality _ _ _ := by apply ConcreteCategory.hom_ext; intro; rfl }
  inv := {
    app _ := ↾fun x => ⟨⟨decode x.val,x.property⟩⟩
    naturality _ _ _ := rfl }
  hom_inv_id := rfl
  inv_hom_id := by
    apply SSet.hom_ext
    intro k
    apply ConcreteCategory.hom_ext
    intro x
    exact Subtype.ext (Large.encode_decode x.val)

theorem spine_anodyne (n : ℕ) : SSet.innerAnodyneExtensions (onDiag (incl (spine n))) := by
  intro X Y p h
  let _ : SSet.InnerFibration p := ⟨h⟩
  exact spine_llp _ _

theorem successive_anodyne (n : ℕ) : SSet.innerAnodyneExtensions (successive n).ι := by
  have e : onDiag (incl (spine n)) ≫ (simplexIso n).hom =
      (spineIso n).hom ≫ (successive n).ι := rfl
  let h : Arrow.mk (onDiag (incl (spine n))) ≅ Arrow.mk (successive n).ι :=
    Arrow.isoMk (spineIso n) (simplexIso n) e.symm
  exact (SSet.innerAnodyneExtensions.arrow_mk_iso_iff h).mp (spine_anodyne n)

end
end WeakUnits.Geometry.Rectangular
