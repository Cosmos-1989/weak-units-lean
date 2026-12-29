module
public import WeakUnits.StrictDiagramHeight

@[expose] public section

/-! # The endpoints for an arbitrary arrow of the indexing category -/

namespace WeakUnits.Theta.Positive.PureSite.Extension
open Site Ordinary Indexed
noncomputable section
open Site.PathRestriction (Solves)
open Cells Cells.Native Cells.Native.Levels Cells.Native.Diagram
open Cells.Native.FreeSource Cells.Plane Cells.Plane.Comparison
variable {J : Category.{0,0}} {R : Indexed.Target J (siteCat 4)} {B : Sides R}
    {O : J.Obj → Type} {E : ∀ a, (objects (O a)).Ends → Type}
    {G : ∀ a, (PathCode.paths (E a)).Ends → Type}
    {K : ∀ a, (free (PathCode.paths (E a)).next (G a)).Ends → Type}

variable {D : J.Obj → Four.{0}} {M : StrictAction (J := J) D} (P : Indexed.Span B M)

abbrev legEnds (j : Fin 2) : (maps (View.height₄.source M) R).obj 0 :=
  (P.endAt j).label

abbrev throughLeg {a b} (f : J.Hom a b) (j : Fin 2) :=
  (M.res f).seq ((P.leg j).val a)

theorem on_arrow {a b} (f : J.Hom a b) (j : Fin 2) :
    (allLabels _ _).app ((cross (View.height₄.source M) R f).app (legEnds P j)) =
      endpoints (A := fun j => B.obj j a) (fun j => (B.labelled j).mark a)
        (throughLeg P f) j := by
  apply Site.Label.ext
  intro x t _
  exact ((legEnds P j).natural f t).symm.trans
    (congrArg ((B.labelled j).mark a).app (Levels.seq₄ (M.res f) ((P.leg j).val a) t).symm)

end
end WeakUnits.Theta.Positive.PureSite.Extension
