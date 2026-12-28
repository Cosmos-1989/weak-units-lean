module
public import Geometry.RepresentativeCellLabels

@[expose] public section

/-! # One path of labellings natural on every positive shape of the original target -/

namespace WeakUnits.Geometry.Localization.ByCylinders
open CategoryTheory Opposite Categories
open scoped Simplicial
open Theta Theta.Site Theta.Positive
open Cells Cells.Native
open Sites.MarkedCompletion RecognitionTest
open scoped WeakUnits.Geometry.Strings WeakUnits.Geometry.Sites WeakUnits.Geometry.Multi
open scoped WeakUnits.Geometry.Terminal WeakUnits.Geometry.Localization.Intrinsic
open scoped WeakUnits.Geometry.Multi.Global
noncomputable section

variable {A B : D.Obj} (g : D.Hom A B)

abbrev labelsTo (A B : D.Obj) :=
  ((tower A).nerve .unit).maps (restrict (site 4) (Sites.read B.obj))

def pushInput : (labelsTo A B).obj 0 :=
  ((onInput A .unit).seq (Positive.arrow (site 4) (Sites.readMap g.hom))).plain

def pullInput : (labelsTo A B).obj 0 :=
  (((choose.map g).read.onNerve.mor .unit).seq (onInput B .unit)).plain

/-- Map the presheaf comparison path into the space of positive
labellings. This keeps all faces and strict compositions compatible. -/
theorem input_path : ∃ u : (labelsTo A B).obj 1,
    Pasting.Arc.atEnd u 0 = pullInput g ∧ Pasting.Arc.atEnd u 1 = pushInput g := by
  let P := (tower A).nerve .unit
  let F := Sites.read (value (representative A))
  let X := Sites.read B.obj
  let l : Mor P (restrict (site 4) F) := Sites.MarkedCompletion.label (marks (representative A))
  let e : Pasting.Map (F.maps X) (labelsTo A B) :=
    (Positive.restriction (site 4) F X).thenMap (l.into (restrict (site 4) X))
  have k : Pasting.KanObject (F.maps X) := Entire.mapping_kan F (input_complete B).fibrant.injective
  obtain ⟨u,h,j⟩ := Indexed.Stage₀.connected k (Sites.same.mp (natural g).1)
  refine ⟨e.app u,?_,?_⟩
  · refine ((e.natural _ u).symm.trans (congrArg e.app h)).trans ?_
    have z := Sites.MarkedCompletion.natural_label
      (Sites.MarkedCompletion.GlobularCylinder.marked (CellModel.toArrow (choose.map g)))
    exact congrArg (fun a => (Mor.seq a (Positive.arrow (site 4) (Sites.readMap (counit B)))).plain) z
  exact (e.natural _ u).symm.trans (congrArg e.app j)

theorem input_joined :
    Joined (Geometry.vertex _ (pullInput g)) (Geometry.vertex _ (pushInput g)) := by
  obtain ⟨u,i,j⟩ := input_path g
  exact ComponentsOfSpace.joined_iff.mpr (Quotient.sound
    (Components.Path.step (G := (labelsTo A B).edges) ⟨u,i,j⟩))

end
end WeakUnits.Geometry.Localization.ByCylinders
