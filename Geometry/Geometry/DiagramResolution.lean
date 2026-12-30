module
public import Geometry.DirectedPrecomposition

@[expose] public section

/-! # Resolution on a functor quasicategory and its fixed diagrams -/
namespace WeakUnits.Geometry.Joyal.Flow
open CategoryTheory Opposite SSet MonoidalCategory MonoidalClosed
open scoped Simplicial
noncomputable section
universe u
variable {X Y Z T : SSet.{u}}
open SimplicialHo
open SSet.HomotopyCategory (homMk)
open Joyal.Prism (atPoint endAt Good)
open Large (encode)
open Tamsamani (Delta)
/-- A simplicial resolution, without a chosen class of equivalences. -/
structure Resolution (X : SSet.{u}) where
  op : X ⟶ X
  unit : Δ[1] ⊗ X ⟶ X
  start : endAt X 0 ≫ unit = 𝟙 X
  finish : endAt X 1 ≫ unit = op

abbrev pull (i : X ⟶ Y) (T : SSet.{u}) :
    (diagrams Y T).HomotopyCategory ⥤ (diagrams X T).HomotopyCategory :=
  mapHomotopyCategory ((pre i).app T)

namespace Resolution
variable (r : Resolution X)

theorem bottom (T : SSet.{u}) :
    mapHomotopyCategory (endAt _ 0 ≫ varySource r.unit T) =
      𝟭 (diagrams X T).HomotopyCategory := by
  rw [vary_end,r.start,pre_id,NatTrans.id_app,map_id]

theorem top (T : SSet.{u}) :
    mapHomotopyCategory (endAt _ 1 ≫ varySource r.unit T) = pull r.op T := by
  rw [vary_end,r.finish]

def action (T : SSet.{u}) : 𝟭 _ ⟶ pull r.op T :=
  eqToHom (r.bottom T).symm ≫ sweep (varySource r.unit T) ≫ eqToHom (r.top T)

theorem fixed [T.Quasicategory] (g : X ⟶ T) (h : Good (r.unit ≫ g)) :
    IsIso ((r.action T).app (named g)) := by
  have i : IsoEdge (X := diagrams X T)
      (atPoint (varySource r.unit T) (vertices X T g)) := by
    rw [vary_at]
    exact (good_iff _).mp h
  have a : IsIso ((sweep (varySource r.unit T)).app (named g)) :=
    iso_at _ (vertices X T g) i
  unfold action
  rw [NatTrans.comp_app,NatTrans.comp_app]
  infer_instance

end Resolution

end
end WeakUnits.Geometry.Joyal.Flow
