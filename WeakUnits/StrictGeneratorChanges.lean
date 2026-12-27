module
public import WeakUnits.RepresentativesOnParts
public import WeakUnits.AllLetterChanges
public import WeakUnits.StrictInput
public import WeakUnits.ComparisonByReplacements

@[expose] public section

/-! # Changes by arbitrary substitutions in a strict target -/

namespace WeakUnits.Cells.Plane.Comparison
open Native Theta Theta.Site Theta.Positive Theta.Collapse Theta.Collapse.Wreath
open Native.Diagram Native.FreeSource Theta.Positive.PureSite
open Band Panel Wiring.Address
open Pasting.Arc (atEnd Joins Realizes Rel)
open PathCode Ribbon
noncomputable section
variable {O : Type} {U : Layer (objects O).next} {G K : U.Ends → Type} {Y : Pre (siteCat 2)}

namespace StrictInput
variable {T : Pre (theta 4)} {R : Pre (siteCat 4)} (u : Presents T R)
    (k : Outer.CompleteSegal T) (a : StrictInput G R)
    (h : AtThree.Coverage a.label)

abbrev newScene (t : Subst G a.toStrictSide.letters) :=
  Change.on t a.toStrictSide.images

include u k h in
/-- Homotopies over generators lift by the three-cell test on the
strict target. The new values can themselves be any composite words. -/
theorem changeRepresentatives (t : Subst G a.toStrictSide.letters) :
    Nonempty (Globes.Representatives (letters₂ G).letterGlobes (top (letters₂ G).core)
      (Globes.pair a.scene (a.newScene t))) := by
  have s := Outer.UnitPaths.Globe.segal k.fibrant
  have e : Fold.Complete Fold.Top.three (Outer.UnitPaths.Globe.cutLast T) := Fold.Top.cut_complete k
  obtain ⟨H⟩ := Thicken.deformation_four u k
  let F := a.toStrictSide.replacements
  let d := (F.labels u.lower s e).tracks H (Fold.Top.cut_fibrant k) e
    (F.covers u.lower s e (a.toStrictSide.covers h))
  have v : a.scene = Change.on (Subst.rename a.assign) a.toStrictSide.images :=
    Site.Label.ext fun t _ => a.agrees t
  rw [v]
  exact ⟨d.allRepresentatives a.assign t⟩

abbrev moves (t : Subst G a.toStrictSide.letters) :=
  ∀ i, Rel (evaluate (Presents.lower₂ R) boundary)
    (a.scene.val ((letters₂ G).letter i) trivial)
    ((a.newScene t).val ((letters₂ G).letter i) trivial)

end StrictInput

end
end WeakUnits.Cells.Plane.Comparison
