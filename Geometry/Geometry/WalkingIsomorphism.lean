module
public import Geometry.WalkingParameter

@[expose] public section

/-! # Natural isomorphisms of the functors induced by the two ends of an interval -/

namespace WeakUnits.Geometry.SimplicialHo
open CategoryTheory Opposite SSet MonoidalCategory
open scoped Simplicial
noncomputable section
universe u
variable {K L P : SSet.{u}}

def vary (K : SSet.{u}) :
    interval.HomotopyCategory ⥤ K.HomotopyCategory ⥤ (interval ⊗ K).HomotopyCategory :=
  Truncated.HomotopyCategory.BinaryProduct.curriedInverse
    ((truncation 2).obj interval) ((truncation 2).obj K)

theorem vary_at (K : SSet.{u}) (i : Fin 2) :
    (vary K).obj (HomotopyCategory.mk (X := interval) (bit i)) =
      mapHomotopyCategory (atBit K i) := by
  refine Truncated.HomotopyCategory.functor_ext (fun _ => rfl) ?_
  intro x y e
  erw [eqToHom_refl,eqToHom_refl,Category.id_comp,Category.comp_id]
  exact Category.id_comp _

def comparison (K : SSet.{u}) (i j : Fin 2) :
    mapHomotopyCategory (atBit K i) ≅ mapHomotopyCategory (atBit K j) :=
  eqToIso (vary_at K i).symm ≪≫ (vary K).mapIso (bitIso i j) ≪≫ eqToIso (vary_at K j)

def through (p : interval ⊗ K ⟶ L) (i j : Fin 2) :
    mapHomotopyCategory (atBit K i ≫ p) ≅ mapHomotopyCategory (atBit K j ≫ p) :=
  eqToIso (map_comp _ _) ≪≫ Functor.isoWhiskerRight (comparison K i j) (mapHomotopyCategory p) ≪≫
    eqToIso (map_comp _ _).symm

end
end WeakUnits.Geometry.SimplicialHo
