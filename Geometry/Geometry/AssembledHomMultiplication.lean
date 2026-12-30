module
public import Geometry.RecursiveHomCategories
public import Geometry.IndexedTowerAssembly
public import WeakUnits.EnrichmentComposition

@[expose] public section

/-! # Reconstruction of a nonunital enrichment and the strict multiplication square -/
namespace WeakUnits.Geometry.GlobularHoms
open CategoryTheory StrictProducts Cells.Native
open Cells.Native.Globular (Model Arrow)
open Enrichment
noncomputable section
variable {n : ℕ} (C : Nonunital n)
abbrev family (x y : C.O) : Model n := (C.hom x y).val

def operation : Operation (family C) where
  mul := C.mul
  assoc {M x y z w} p q s :=
    C.associative (x := x) (y := y) (z := z) (t := w) (A := ⟨M⟩) p q s

def homIso (x y : C.O) :
    GlobularRows.object (present (operation C) x y) ≅ C.hom x y :=
  GlobularRows.identify _ (ModelFor.own _)

def recovered (r : (tower (operation C)).Recursive) : Nonunital n :=
  enriched (L := front C.O n) (j := Nat.zero_lt_succ n) (V := baseModel (operation C))
    r (levelBound n) PUnit.unit

theorem multiplication_square (r : (tower (operation C)).Recursive) (x y z : C.O) :
    (recovered C r).mul x y z ≫ (homIso C x z).hom =
      Globular.Products.onArrows (homIso C x y).hom (homIso C y z).hom ≫ C.mul x y z :=
  Enrichment.square (operation C) (x := x) (y := y) (z := z) r
    (Globular.Products.first _ _) (Globular.Products.second _ _)

end
end WeakUnits.Geometry.GlobularHoms
