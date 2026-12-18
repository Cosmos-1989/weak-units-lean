module
public import WeakUnits.LabelledTranslations
public import WeakUnits.CoherentRepresentative

@[expose] public section

/-! # The idempotence and two translation tests in the four target hom families -/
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

def HasTranslations :=
  U.cmp₁.HasTranslations U.model.rel1 ∧ U.cmp₂.HasTranslations U.model.rel2 ∧
  U.cmp₃.HasTranslations U.model.rel3 ∧ U.cmp₄.HasTranslations U.model.equal4

theorem hasTranslations (c : Outer.Rezk X) : U.HasTranslations :=
  ⟨U.cmp₁.has_translations (good U.fibrant (site 4)) (U.detects₁ c),
   U.cmp₂.has_translations (good U.fibrant (site 4)).next (U.detects₂ c),
   U.cmp₃.has_translations (good U.fibrant (site 4)).next.next (U.detects₃ c),
   U.cmp₄.has_translations (good U.fibrant (site 4)).next.next.next U.detects₄⟩

theorem translated (f : SegalFibrant (Support.thetaSystem 4) X)
    (k : (topRim 3).ZeroFibres X) (c : Outer.Rezk X) :
    ∃ (U : Representative X) (p : Mor U.grids.discrete (Theta.Positive.restrict (site 4) X)),
      Coherent U.model ∧ U.Realizes p ∧ U.HasTranslations :=
  ⟨build f k,(build f k).labelling,(build f k).coherent c,(build f k).realizes_all,
    (build f k).hasTranslations c⟩
end
end Representative
end WeakUnits.Rewriting.Construction
