module
public import Geometry.BasedObstruction
public import Geometry.FreeTowerHomotopies

@[expose] public section

/-! # The four tests for prescribed maps at every nongenerating two-cell -/
namespace WeakUnits.Geometry.FreeTowers
open CategoryTheory Opposite
open scoped Simplicial
noncomputable section
open Theta Theta.Site Theta.Positive Theta.Positive.PureSite
open Theta.Positive.PureSite.Term (Cell PresentationData presentations)
open Theta.Indexed Theta.Indexed.Computads Theta.Indexed.CellLevel
open Cells Cells.Native Cells.Native.FreeSource Cells.Native.Diagram
open Cells.Native.Levels
open Adjoin
variable {n r : ℕ} {U : SetPre (siteCat n)} {Y : Pre (siteCat n)}
    {O : Type} {T : Pre (theta 4)} {R : Pre (siteCat 4)}

open Sites Sites.Prescribed LocalExtension

/-- No choice of a syntactic presentation of the two layers is required.
The same obstruction works at every vertex of the presentation nerve. -/
theorem face_extension {X : Full (theta 4)} {Z : Diagrams.Pure}
    (k : Complete X) (t : Truncated X) (u : Replacement X Z)
    (E : Adjoin at₁ (onObjectsOnly O)) (F : Adjoin at₂ E.out)
    (p : Cell (at₂.hi.nerve F.out)) (h : ¬ F.generator p) :
    BasedOnMaps p (Presents.lower₂ (extend Z)) :=
  based_on_maps ((from_replacement k t u).2.1 E F p h) ((faces_data E F).connected p h)

end
end WeakUnits.Geometry.FreeTowers
