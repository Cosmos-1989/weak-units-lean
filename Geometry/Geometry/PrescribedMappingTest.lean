module
public import Geometry.EnrichedSpaceComparisons

@[expose] public section

/-! # Mapping out of the prescribed completion as a test on both variables -/
namespace WeakUnits.Geometry.Sites.MarkedCompletion.Bivariant
open CategoryTheory Opposite
open Theta Theta.Site Theta.Positive
open Disks (globes)
noncomputable section
variable {n : ℕ}
/-- This functor uses the chosen realization before the cylinder comparison. -/
def prescribedMaps (n : ℕ) : Pairs n ⥤ SSet.{0} where
  obj a := Mapping ((prescribedFunctor n).obj a.1.unop) (value a)
  map f := onMaps ((prescribedFunctor n).map f.1.unop) f.2.hom
  map_id a := (congrArg (fun p => onMaps p (𝟙 (value a)))
    ((prescribedFunctor n).map_id a.1.unop)).trans (onMaps_id _ _)
  map_comp f g := (congrArg (fun p => onMaps p (f.2.hom ≫ g.2.hom))
    ((prescribedFunctor n).map_comp g.1.unop f.1.unop)).trans (onMaps_comp _ _ _ _)

def prescribedAt (a : Pairs n) :
    (mappings n).obj a ≅ (prescribedMaps n).obj a where
  hom := onMaps ((comparison n).inv.app a.1.unop) (𝟙 (value a))
  inv := onMaps ((comparison n).hom.app a.1.unop) (𝟙 (value a))
  hom_inv_id := by
    erw [← onMaps_comp,Iso.hom_inv_id_app,Category.id_comp,onMaps_id]
    rfl
  inv_hom_id := by
    erw [← onMaps_comp,Iso.inv_hom_id_app,Category.id_comp,onMaps_id]
    rfl

def prescribedIso (n : ℕ) : mappings n ≅ prescribedMaps n :=
  NatIso.ofComponents prescribedAt (by
    intro a b f
    change onMaps ((realization n).map f.1.unop) f.2.hom ≫
      onMaps ((comparison n).inv.app b.1.unop) (𝟙 (value b)) =
        onMaps ((comparison n).inv.app a.1.unop) (𝟙 (value a)) ≫
        onMaps ((prescribedFunctor n).map f.1.unop) f.2.hom
    rw [← onMaps_comp,← onMaps_comp,Category.comp_id,Category.id_comp,
      (comparison n).inv.naturality f.1.unop])

def prescribedTest (n : ℕ) : Test (prescribedMaps n) :=
  ⟨(prescribedIso n).hom,fun a => equivalent
    (Small.equivalence.mp (Small.iso ((prescribedIso n).app a)))⟩

end
end WeakUnits.Geometry.Sites.MarkedCompletion.Bivariant
