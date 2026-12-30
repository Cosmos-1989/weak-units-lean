module
public import WeakUnits.PureRoofTest

@[expose] public section

/-! # A single path between the pure labels of two equal strict maps -/
namespace WeakUnits.Theta.Indexed
open Site Ordinary Cells Cells.Native Cells.Native.Levels
open Positive Positive.PureSite
open FourNerve
noncomputable section
variable {A B D : Four.{0}} {X : Pre (theta 4)} {Z : Pre (siteCat 4)}
    {u : Presents X Z} {v : AtThree.FullLabels A Z} {w : AtThree.FullLabels B Z}
    {f : Transform (real A) X} {g : Transform (real B) X}
    {p : StrictMap D A} {q : StrictMap D B}

open Pasting.Arc (atEnd)

theorem label_path_iff (k : InjectiveFibrant Z) (a b : AtThree.FullLabels A Z) :
    (chartSpace A Z).cls a = (chartSpace A Z).cls b ↔
      ∃ h : (chartSpace A Z).obj 1, atEnd h 0 = a ∧ atEnd h 1 = b := by
  constructor
  · intro e
    obtain ⟨p,l,r⟩ := Pasting.Families.lift_eq (space_kan k (full (nerve₄ A)))
      (congrArg (allLabels _ _).components e)
    exact ⟨(asMaps _ _).app p,congrArg (asMaps _ _).app l,congrArg (asMaps _ _).app r⟩
  · rintro ⟨p,rfl,rfl⟩
    exact Pasting.Arc.same p

theorem pure_arrows {U V : DefinitionSeven.source.Obj}
    (a b : DefinitionSeven.source.Hom U V) {u : Presents (real V.val) Z}
    {v : AtThree.FullLabels V.val Z} (m : InducesLabel u v (Transform.id _)) :
    DefinitionSeven.source.embed.map a = DefinitionSeven.source.embed.map b ↔
      ∃ h : (chartSpace U.val Z).obj 1, atEnd h 0 = (on₄ a.val).seq v ∧
        atEnd h 1 = (on₄ b.val).seq v :=
  (DefinitionSeven.strict_equal a b).trans
    ((strict_label_iff m a.property.unital b.property.unital).trans
      (label_path_iff u.fibrant _ _))

end
end WeakUnits.Theta.Indexed
