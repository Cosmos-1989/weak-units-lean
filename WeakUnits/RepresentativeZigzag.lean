module
public import WeakUnits.RealizedRepresentative
public import WeakUnits.RealizationCover
public import WeakUnits.LambdaNaturality

@[expose] public section

/-! # The four arrows through the marked bridge of the strict representative -/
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

open Realization

def bridgeMarks := U.marks.pull U.left

def firstLeg : Marking.Hom U.bridgeMarks U.marks := U.marks.projection U.left

theorem first_covers : U.firstLeg.Covers := U.marks.covers U.left U.weak

theorem first_pointwise : Pointwise (send U.firstLeg) :=
  sends_cover _ U.first_covers (fun x => .of_trivial (U.weak x))

theorem along_left : (U.bridge.maps _).cls U.right.plain =
    (U.bridge.maps _).cls (U.left.seq U.labelling).plain :=
  Quotient.sound (Components.Path.step U.solution.edge)

theorem right_marked (c : Outer.Rezk X) : (U.bridgeMarks.valid X).has U.right.plain :=
  marked_span U.firstLeg U.labelling (U.marked c) U.right U.along_left

def rightLeg (c : Outer.Rezk X) : Transform (Realization.realize U.bridgeMarks) (Lambda.obj X) :=
  Lambda.link _ (U.targetComplete c) U.right (U.right_marked c)

theorem right_square (c : Outer.Rezk X) :
    (Realization.insert U.bridgeMarks).seq (arrow (site 4) (U.rightLeg c)) =
      U.right.seq (arrow (site 4) (Lambda.unit X)) :=
  Lambda.square _ _ _ _

theorem right_test (c : Outer.Rezk X) : Pointwise (U.rightLeg c) ↔ U.Universal c :=
  span_test U.firstLeg U.labelling (U.marked c) U.right U.along_left U.first_covers
    (fun x => .of_trivial (U.weak x)) (U.targetComplete c)

theorem zigzag (c : Outer.Rezk X) :
    Pointwise (send U.firstLeg) ∧ Pointwise (Lambda.unit X) ∧
    (Pointwise (U.rightLeg c) ↔ Pointwise (U.compare c)) ∧
    (Realization.insert U.bridgeMarks).seq (arrow (site 4) (send U.firstLeg)) =
      U.left.seq U.realizationLabel ∧
    (Realization.insert U.bridgeMarks).seq (arrow (site 4) (U.rightLeg c)) =
      U.right.seq (arrow (site 4) (Lambda.unit X)) :=
  ⟨U.first_pointwise,Lambda.pointwise (U.targetComplete c),
    (U.right_test c).trans (U.comparison_iff c).symm,natural U.firstLeg,U.right_square c⟩
end
end Representative
end WeakUnits.Rewriting.Construction
