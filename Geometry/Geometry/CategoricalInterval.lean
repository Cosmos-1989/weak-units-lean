module
public import Geometry.WalkingIsomorphism
public import Geometry.SmallInternalHom

@[expose] public section

/-! # Equivalences witnessed by a single walking isomorphism in each direction -/

namespace WeakUnits.Geometry.SimplicialHo
open CategoryTheory Opposite SSet MonoidalCategory
open scoped Simplicial
noncomputable section
universe u
variable {K L P : SSet.{u}}

open MonoidalClosed
variable {f g : K ⟶ L} {s : L ⟶ K}

/-- A single interval, with both specified endpoints. -/
def Related (f g : K ⟶ L) : Prop :=
  ∃ H : interval ⊗ K ⟶ L, atBit K 0 ≫ H = f ∧ atBit K 1 ≫ H = g

structure Inverses (f : K ⟶ L) (s : L ⟶ K) : Prop where
  unit : Related (𝟙 K) (f ≫ s)
  counit : Related (𝟙 L) (s ≫ f)

theorem Related.iso (h : Related f g) :
    Nonempty (mapHomotopyCategory f ≅ mapHomotopyCategory g) := by
  obtain ⟨p,rfl,rfl⟩ := h
  exact ⟨through p 0 1⟩

def Inverses.equivalence (d : Inverses f s) :
    K.HomotopyCategory ≌ L.HomotopyCategory :=
  CategoryTheory.Equivalence.mk (mapHomotopyCategory f) (mapHomotopyCategory s)
    (eqToIso (map_id K).symm ≪≫ d.unit.iso.some ≪≫ eqToIso (map_comp f s))
    (eqToIso (map_comp s f).symm ≪≫ d.counit.iso.some.symm ≪≫ eqToIso (map_id L))

def before (h : interval ⊗ K ⟶ L) (P : SSet.{u}) :
    interval ⊗ (ihom L).obj P ⟶ (ihom K).obj P :=
  curry ((α_ K interval _).inv ≫ ((β_ K interval).hom ≫ h) ▷ _ ≫ (ihom.ev L).app P)

theorem before_at (h : interval ⊗ K ⟶ L) (P : SSet.{u}) (i : Fin 2) :
    atBit _ i ≫ before h P = (pre (atBit _ i ≫ h)).app P := by
  apply uncurry_injective
  rw [before,uncurry_natural_left,uncurry_curry,uncurry_pre]
  rfl

def after (P : SSet.{u}) (h : interval ⊗ K ⟶ L) :
    interval ⊗ (ihom P).obj K ⟶ (ihom P).obj L :=
  curry ((α_ P interval _).inv ≫ (β_ P interval).hom ▷ _ ≫ (α_ interval P _).hom ≫
    interval ◁ (ihom.ev P).app K ≫ h)

theorem after_at (P : SSet.{u}) (h : interval ⊗ K ⟶ L) (i : Fin 2) :
    atBit _ i ≫ after P h = (ihom P).map (atBit _ i ≫ h) := by
  apply uncurry_injective
  rw [after,uncurry_natural_left,uncurry_curry,uncurry_ihom_map]
  rfl

end
end WeakUnits.Geometry.SimplicialHo
