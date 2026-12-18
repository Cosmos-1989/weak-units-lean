module
public import WeakUnits.TopComparison

@[expose] public section

/-! # Identity classes at all levels of the chosen strict four-dimensional model -/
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

variable (c : Outer.Rezk X)
include U c

theorem reg₀ : Outer.Regular (W := site 3) (X := X) (E₀ X) :=
  Outer.regular (S := Support.thetaSystem 3) (good U.fibrant (site 4))
    (Outer.Total.first c)

theorem reg₁ : Outer.Regular (W := site 2) (X := (T₁ X)) (E₁ X) :=
  Outer.regular (S := Support.thetaSystem 2) (good U.fibrant (site 4)).next
    (Outer.Total.first (Outer.Total.next c))

theorem reg₂ : Outer.Regular (W := site 1) (X := (T₂ X)) (E₂ X) :=
  Outer.regular (S := Support.thetaSystem 1) (good U.fibrant (site 4)).next.next
    (Outer.Total.first (Outer.Total.next c).next)

theorem reg₃ : Outer.Regular (W := site 0) (X := (T₃ X)) (E₃ X) :=
  Outer.regular (S := Support.thetaSystem 0) (good U.fibrant (site 4)).next.next.next
    (Outer.Total.first (Outer.Total.next c).next.next)

theorem detects₃ : U.cmp₃.Detects U.model.rel3 :=
  fun _ x y => U.cmp₄.descend (U.reg₃ c) (U.detects₄) x y

theorem detects₂ : U.cmp₂.Detects U.model.rel2 :=
  fun _ x y => U.cmp₃.descend (U.reg₂ c) (U.detects₃ c) x y

theorem detects₁ : U.cmp₁.Detects U.model.rel1 :=
  fun _ x y => U.cmp₂.descend (U.reg₁ c) (U.detects₂ c) x y

theorem identities : U.model.IdentityClasses :=
  ⟨U.cmp₁.units (U.reg₀ c).binary (U.detects₁ c),
   U.cmp₂.units (U.reg₁ c).binary (U.detects₂ c),
   U.cmp₃.units (U.reg₂ c).binary (U.detects₃ c),
   U.cmp₄.units (U.reg₃ c).binary U.detects₄⟩

omit U in
theorem strict_identities (f : SegalFibrant (Support.thetaSystem 4) X)
    (k : (topRim 3).ZeroFibres X) :
    ∃ (U : Representative X) (p : Mor U.grids.discrete (Theta.Positive.restrict (site 4) X)),
      U.model.IdentityClasses ∧ U.Realizes p :=
  ⟨build f k,(build f k).labelling,(build f k).identities c,(build f k).realizes_all⟩
end
end Representative
end WeakUnits.Rewriting.Construction
