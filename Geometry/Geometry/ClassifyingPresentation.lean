module
public import Geometry.InvertingFamilies

@[expose] public section

/-! # From the ordinary Mathlib nerve through strings to the complete presentation -/

namespace WeakUnits.Geometry.Localization
open CategoryTheory Opposite Categories Bisimplicial
open scoped Simplicial
noncomputable section
open Rezk.Kan.MG (Chain)
open Ordinary (Relative RelFun)
variable {C D E : Relative.{1,0}} {H Z : Diagram.{1}} {m n k : ℕ}

open Rezk.Kan hiding pre post
variable {K L : SSet.{1}}

open Strings (identification classifying push comparison)
variable [(weak C).IsMultiplicative] [(weak D).IsMultiplicative]

theorem identities (C : Relative.{1,0}) [(weak C).IsMultiplicative] : MG.Ids C :=
  fun x => (weak C).id_mem ⟨x⟩

abbrev localized (C : Relative.{1,0}) := write (CSS.presentation C)

def localize (C : Relative.{1,0}) [(weak C).IsMultiplicative] :
    ordinary C ⟶ localized C :=
  (plain C).inv ≫ induced (MG.localize (identities C))

def grids (C : Relative.{1,0}) [(weak C).IsMultiplicative] :
    write (Rezk.nerve C) ≅ classifying C := identification C

theorem grids_square (F : RelFun C D) :
    induced (Rezk.nerveMap F) ≫ (grids D).hom = (grids C).hom ≫ push F := comparison F

def strings (C : Relative.{1,0}) [(weak C).IsMultiplicative] :
    ordinary C ⟶ classifying C :=
  (plain C).inv ≫ induced (MG.includeNerve (identities C)) ≫ (grids C).hom

def attach (C : Relative.{1,0}) [(weak C).IsMultiplicative] :
    classifying C ⟶ localized C :=
  (grids C).inv ≫ induced (CSS.insert C)

def transport (F : RelFun C D) : localized C ⟶ localized D := induced (CSS.induced F)

theorem complete (C : Relative.{1,0}) : Complete (localized C) :=
  (complete_iff _).mpr (CSS.isComplete C)

theorem attach_universal (C : Relative.{1,0}) [(weak C).IsMultiplicative] (d : Complete H) :
    RLP (pre (attach C) H) :=
  rlp_comp (isomorphism_rlp (grids C).symm H)
    (on_write (CSS.presentation_property C d))

theorem triangle (C : Relative.{1,0}) [(weak C).IsMultiplicative] :
    strings C ≫ attach C = localize C := by
  unfold strings attach
  rw [Category.assoc,Category.assoc,Iso.hom_inv_id_assoc]
  rfl

theorem natural (F : RelFun C D) :
    localize C ≫ transport F = ordinaryMap F ≫ localize D := by
  unfold localize transport
  rw [← Category.assoc (ordinaryMap F),← square,Category.assoc,Category.assoc]
  rfl

theorem grid_natural (F : RelFun C D) :
    (grids C).inv ≫ induced (Rezk.nerveMap F) = push F ≫ (grids D).inv := by
  rw [Iso.inv_comp_eq,← Category.assoc,← grids_square,Category.assoc,Iso.hom_inv_id,Category.comp_id]

theorem attach_natural (F : RelFun C D) :
    attach C ≫ transport F = push F ≫ attach D := by
  unfold attach transport
  rw [← Category.assoc (push F),← grid_natural,Category.assoc,Category.assoc]
  rfl

end
end WeakUnits.Geometry.Localization
