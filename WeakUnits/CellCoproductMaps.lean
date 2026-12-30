module
public import WeakUnits.SiteAttachment
public import WeakUnits.OccupiedSummands
public import WeakUnits.SumPresentations
public import WeakUnits.EnrichedAttachment

@[expose] public section

/-! # The four maps for simultaneous attachment of a family of presheaves -/
namespace WeakUnits.Theta.Site.Attachment
noncomputable section
variable {C : Cat} {X : SetPre C} {A B : Part X} {I : Type}
    {Y : I → SetPre C} {U : ∀ i, Part (Y i)} (D : Site.Attachment A B Y U)
open Theta.Positive.Assembly

def onCell (i : I) : NatMap (Y i) B.asPre :=
  ⟨fun t => ⟨(D.atCell i).app t,D.land i t⟩,fun f t => Subtype.ext ((D.atCell i).natural f t)⟩

def onBoundary (i : I) : NatMap (U i).asPre A.asPre :=
  ⟨fun t => ⟨(D.atCell i).app t.val,(D.boundary _ _).mpr t.property⟩,
    fun f t => Subtype.ext ((D.atCell i).natural f t.val)⟩

def advance : NatMap A.asPre B.asPre :=
  ⟨fun t => ⟨t.val,D.old t.val t.property⟩,fun _ _ => rfl⟩

abbrev spaces (Y : I → SetPre C) := fun i => (Y i).const
abbrev rims (U : ∀ i, Part (Y i)) := fun i => (U i).asPre.const

def edge (U : ∀ i, Part (Y i)) : Transform (fullSum (rims U)) (fullSum (spaces Y)) :=
  Sums.casesMap fun i => (U i).embed.const.thenMap (includeSum (spaces Y) i)

def walls : Transform (fullSum (rims U)) A.asPre.const :=
  Sums.casesMap fun i => (D.onBoundary i).const

def fill : Transform (fullSum (spaces Y)) B.asPre.const :=
  Sums.casesMap fun i => (D.onCell i).const

theorem leg (i : I) :
    (includeSum (rims U) i).thenMap (edge U) =
      (U i).embed.const.thenMap (includeSum (spaces Y) i) := rfl

theorem commute : (edge U).thenMap D.fill = D.walls.thenMap D.advance.const := rfl

theorem mono : SmallObject.Mono (edge U) := by
  rintro x m ⟨i,⟨s,h⟩⟩ ⟨j,⟨t,k⟩⟩ e
  change (⟨i,s⟩ : Σ k, (Y k).obj x) = ⟨j,t⟩ at e
  cases e
  rfl

end
end WeakUnits.Theta.Site.Attachment
