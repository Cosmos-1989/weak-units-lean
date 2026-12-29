module
public import WeakUnits.RaisedJoins
public import WeakUnits.HeightSubdomains
public import WeakUnits.ChangingTwoCells

@[expose] public section

/-! # Strict two-dimensional inputs read as labels on the full four-site -/

namespace WeakUnits.Theta.Positive.PureSite.Extension
open Site Collapse
noncomputable section
open Cells Cells.Native Cells.Native.Levels Cells.Native.Diagram
open Cells.Native.FreeSource
open Indexed Cells.Plane Cells.Plane.Comparison
variable {n : Nat} {N : System initial.{0} (site n)} {M : System initial.{0} (site (n+1))}
    {O : Type} {E : (objects O).Ends → Type} {G : (PathCode.paths E).Ends → Type}
    {K : (free (PathCode.paths E).next G).Ends → Type}
    {P : Four.{0}} {R : Pre (siteCat 4)}
open Pasting.Arc (atEnd Joins)
open Domains (onPart)
variable (a b : StrictInput G R)

abbrev fourScene (a : StrictInput G R) := (height₂ R G).total.to.app a.scene

abbrev core (R : Pre (siteCat 4)) (G : (PathCode.paths E).Ends → Type) :=
  (height₂ R G).part (letters₂ G).core

abbrev old (R : Pre (siteCat 4)) (G : (PathCode.paths E).Ends → Type) :
    Below ((height₂ R G).part (Term.skeletonOf (pureNerve (two G)))) (core R G) :=
  (height₂ R G).mono (letters₂ G).letterGlobes.old

theorem scene_eq (l : AtThree.FullLabels P R) (f : StrictMap (free₂ G) P) :
    fourScene (input l f) = ((on₄ f).seq l).label := by
  refine Eq.trans ?_ (from_two (A := fun _ => P) (fun _ => l) (fun _ => f) 0)
  exact congrArg (height₂ R G).total.to.app (Site.Label.ext (fun t _ => (Levels.value l f t).symm))

end
end WeakUnits.Theta.Positive.PureSite.Extension
