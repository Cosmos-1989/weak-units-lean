module
public import WeakUnits.RepresentativeUnits
public import WeakUnits.CompatibleProducts

@[expose] public section

/-! # Canonical representatives have coherent identity classes for all six lower products -/
namespace WeakUnits.Rewriting.Construction
open Theta Site Collapse Interval Enriched Boundary Computad
variable {X : Pre (theta 4)}
open Cells Computad.Ambient
namespace Representative
variable (U : Representative X)

open Theta.Positive
variable {x : (theta 4).Obj} {m : Nat}
noncomputable section

open Family
open Theta.Positive.Boundary (under closed suspended good)

theorem paired₀ : U.val₀.Paired := fun k => False.elim k

theorem paired₁ : U.val₁.Paired :=
  U.D.select₀.down_paired U.D.good₁ (by decide) U.val₀
    (good U.fibrant (site 4)) U.paired₀

theorem paired₂ : U.val₂.Paired :=
  U.D.select₁.down_paired U.D.good₂ (by decide) U.val₁
    (good U.fibrant (site 4)).next U.paired₁

theorem paired₃ : U.val₃.Paired :=
  U.D.select₂.down_paired U.D.good₃ (by decide) U.val₂
    (good U.fibrant (site 4)).next.next U.paired₂

theorem coherent (c : Outer.Rezk X) : Coherent U.model where
  has := U.identities c
  inTwo :=
    U.D.select₁.compatible U.D.good₂ (by decide) U.D.select₂ U.val₁ U.mem₂
      (U.reg₁ c) (U.detects₂ c) U.paired₁
  inThree :=
    U.D.select₂.compatible U.D.good₃ (by decide) U.D.select₃ U.val₂ U.mem₃
      (U.reg₂ c) (U.detects₃ c) U.paired₂
  inFour :=
    U.D.select₃.compatible U.D.good₄ (by decide) U.select₄ U.val₃ U.mem₄
      (U.reg₃ c) U.detects₄ U.paired₃

/-- The algebraic part of recognition, with every globe lifting
over the prescribed lower cells. -/
theorem strict_with_units (f : SegalFibrant (Support.thetaSystem 4) X)
    (k : (topRim 3).ZeroFibres X) (c : Outer.Rezk X) :
    ∃ (U : Representative X) (p : Mor U.grids.discrete (Theta.Positive.restrict (site 4) X)),
      Coherent U.model ∧ U.Realizes p :=
  ⟨build f k,(build f k).labelling,(build f k).coherent c,(build f k).realizes_all⟩
end
end Representative
end WeakUnits.Rewriting.Construction
