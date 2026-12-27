module
public import WeakUnits.LabelRelations

@[expose] public section

/-! # Invariance of coverage along a path with moving boundary -/

namespace WeakUnits.Theta.Indexed
open Site Ordinary Cells Cells.Native Cells.Native.Levels
open Positive Positive.PureSite
open Pasting (Simp Map)
open Pasting.Arc (atEnd fibre Rel to_fibre from_fibre Joins)
open CellLevel
noncomputable section
variable {A : Four.{0}} {Z : Pre (siteCat 4)} {v : AtThree.FullLabels A Z}
namespace CellLevel
variable {n : Nat} (L : CellLevel n) (Y : Pre (siteCat (n+1)))
    (empty : (L.lo.nerve A).obj none → False)

def cutLabels (empty : (L.lo.nerve A).obj none → False) : Map (labels (L.hi.nerve A) Y)
    (labels (L.lo.nerve A) (Lower.restrict Y)) where
  app p := {
    app := by
      rintro (_|x) t
      · exact (empty t).elim
      exact p.app ((L.rim.coord A).inc t)
    natural := by
      rintro (_|x) (_|y) f t
      · exact (empty t).elim
      · cases f
      · exact (empty t).elim
      exact (congrArg p.app ((L.rim.coord A).natural f t)).trans (p.natural (upMap f) _) }
  natural := by
    intro k l f p
    apply Site.NatMap.ext
    rintro (_|x) t
    · exact (empty t).elim
    rfl

variable (p : (labels (L.hi.nerve A) Y).obj 1)
    (r : L.HasRims) (k : InjectiveFibrant Y)

include empty r in
theorem boundary_trace (w : L.wall A) :
    ∃ s : (space ((bound (n+1)).sk (peak (n+1))) Y).obj 1,
      ∀ i, s.val _ ((bound _).source (L.rim.sides.face i) (up_low _)) =
        p.app ((L.rim.coord A).inc (L.side w i)) :=
  r (A := A) (Z := Y) ((L.cutLabels Y empty).app p) w

include empty r k in
theorem covers_along (i j : Fin 2) (c : L.CoversCells (Z := Y) (atEnd p i)) :
    L.CoversCells (Z := Y) (atEnd p j) := by
  intro w y h
  obtain ⟨s,t⟩ := L.boundary_trace Y empty p r w
  have z : (boundaryMap Y).app y = atEnd s j := by
    refine L.rim.detects fun l => (h l).trans ?_
    exact congrArg (fun q => atEnd (X := Y.obj (up (topShape n))) q j) (t l).symm
  obtain ⟨g,rfl,d⟩ := Pasting.Arc.lift (evaluate_fib k _) s j y z
  have u : (boundaryMap Y).app (atEnd g i) = atEnd s i :=
    (Pasting.Arc.natural (boundaryMap Y) g i).trans (congrArg (fun q => atEnd q i) d)
  obtain ⟨x,e⟩ := c w (atEnd g i) (fun l => (Site.Label.at_eq u _
    ((bound _).source (L.rim.sides.face l) (up_low _))).trans
      (congrArg (fun q => atEnd (X := Y.obj (up (topShape n))) q i) (t l)))
  have a : (boundaryMap Y).app (p.app (L.disk ⟨w,x⟩)) = s :=
    L.rim.detects fun l => (p.natural _ _).symm.trans
      ((congrArg p.app (L.face ⟨w,x⟩ l)).trans (t l).symm)
  exact ⟨x,Pasting.Arc.carry (evaluate_fib k _) (d.trans a.symm) i j e⟩

include k in
theorem separates_along (i j : Fin 2) (c : L.Distinguishes (Z := Y) (atEnd p i)) :
    L.Distinguishes (Z := Y) (atEnd p j) := by
  intro w x y e
  have a : (boundaryMap Y).app (p.app (L.disk ⟨w,x⟩)) =
      (boundaryMap Y).app (p.app (L.disk ⟨w,y⟩)) := by
    apply L.rim.detects
    intro l
    exact ((p.natural _ _).symm.trans (congrArg p.app (L.face ⟨w,x⟩ l))).trans
      ((p.natural _ _).symm.trans (congrArg p.app (L.face ⟨w,y⟩ l))).symm
  exact c w x y (Pasting.Arc.carry (evaluate_fib k _) a j i e)

end CellLevel

end
end WeakUnits.Theta.Indexed
