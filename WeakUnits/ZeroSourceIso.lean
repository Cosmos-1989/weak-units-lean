module
public import WeakUnits.ZeroTowerFunctions
public import WeakUnits.RelativeIsoLocalization

@[expose] public section

/-! # The zero-dimensional source is isomorphic to the relative category of sets -/
namespace WeakUnits.Cells.Native.Globular
open Theta Theta.Site Theta.Strings Theta.Collapse.Wreath Theta.Positive
open Outer (CompleteSegal)
open Realization (Pointwise)
open Rect.Multi (truncated)
open Labels (ground groundLabel value complete_ground)
open Rezk.Kan
open Ordinary (Relative RelFun)
open Tamsamani.Zero (Bij)
noncomputable section
namespace Ground
variable {A B D : Model 0}

open Tamsamani.Zero (sets)
def forget : RelFun (source 0) sets.{0} where
  obj := carrier
  map := underlying
  one := ident
  mul := compose
  weak f := (weak f).mp

theorem iso : RelativeIso forget where
  injective := fun {A B} e =>
    (section_eq A).symm.trans ((congrArg asModel e).trans (section_eq B))
  surjective := fun X => ⟨asModel X,rfl⟩
  faithful := fun {x y} => @faithful x y
  full := full
  reflects f := (weak f).mpr

def embed : RelFun sets.{0} (source 0) where
  obj := asModel
  map := lift
  one _ := faithful (ident _).symm
  mul f g := faithful (compose (lift f) (lift g)).symm
  weak f h := (weak (lift f)).mpr h

theorem round_trip : embed.follow forget = RelFun.identity sets.{0} := rfl

theorem embed_eq : embed = iso.inverse := by
  calc
    embed = embed.follow (forget.follow iso.inverse) := by rw [iso.forward_inv]; rfl
    _ = iso.inverse := rfl

theorem reverse : forget.follow embed = RelFun.identity (source 0) := by
  rw [embed_eq,iso.forward_inv]

theorem localized : MG.Equivalence forget ∧ MG.Equivalence embed := by
  rw [embed_eq]
  exact ⟨iso.localization,iso.inverse_localization⟩

end Ground
end
end WeakUnits.Cells.Native.Globular
