module
public import WeakUnits.RepresentativeSquares
public import WeakUnits.UnitTransport

@[expose] public section

/-! # Every map compatible with the globe labels preserves all four identity classes -/
namespace WeakUnits.Rewriting.Construction
open Theta Site Collapse Interval Enriched Boundary Computad
variable {X : Pre (theta 4)}
open Cells Computad.Ambient
namespace Representative
variable (U : Representative X)

open Theta.Positive
variable {x : (theta 4).Obj}
noncomputable section

open Family
open Theta.Positive.Boundary (under closed suspended good)

open Theta.Disks (globes)
open Outer (CompleteSegal)
open Family.Mark (ValueTest step_display represents)
variable (c : Outer.Rezk X)

open Model (Level Data Valid MapOver)
open Family.Mark (fibres value_tip homSection_eq)

open Outer.DK (onHomAt)
open Outer.Transport (underMap)
variable {Y : Pre (theta 4)} (V : Representative Y)
    (F : Transform X Y) (g : StrictMap U.model V.model)

namespace Above
variable {U V F g} (m : U.Above V F g) (d : Outer.Rezk Y)
open Model.Level (Commutes)

include m c d

theorem unital : StrictMap.Unital g := by
  constructor
  · intro a x e h
    apply (V.cmp₁.acts (V.reg₀ d).binary (V.detects₁ d) _ _).mpr
    exact Outer.Transport.unitAt F (m.points x)
      (.of_eq (m.edges _ e))
      ((U.cmp₁.acts (U.reg₀ c).binary (U.detects₁ c) x e).mp h)
  · intro a x e h
    apply (V.cmp₂.acts (V.reg₁ d).binary (V.detects₂ d) _ _).mpr
    exact Outer.Transport.unitAt (underMap F) (m.edges a x)
      (.of_eq (m.diagrams _ e))
      ((U.cmp₂.acts (U.reg₁ c).binary (U.detects₂ c) x e).mp h)
  · intro a x e h
    apply (V.cmp₃.acts (V.reg₂ d).binary (V.detects₃ d) _ _).mpr
    exact Outer.Transport.unitAt (underMap (underMap F)) (m.diagrams a x)
      (.of_eq (m.changes _ e))
      ((U.cmp₃.acts (U.reg₂ c).binary (U.detects₃ c) x e).mp h)
  · intro a x e h
    apply (V.cmp₄.acts (V.reg₃ d).binary V.detects₄ _ _).mpr
    exact Outer.Transport.unitAt (underMap (underMap (underMap F))) (m.changes a x)
      (m.cells _ e)
      ((U.cmp₄.acts (U.reg₃ c).binary U.detects₄ x e).mp h)
end Above
end
end Representative
end WeakUnits.Rewriting.Construction
