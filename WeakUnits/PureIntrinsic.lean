module
public import WeakUnits.ImageRecursive
public import WeakUnits.PureLabelRelations

@[expose] public section

/-! # Recovering intrinsic weak units from pure component tests -/

namespace WeakUnits.Theta.Indexed
open Site Ordinary Cells Cells.Native Cells.Native.Levels
open Positive Positive.PureSite
open Pasting (Simp Map)
open Pasting.Arc (atEnd fibre Rel to_fibre from_fibre Joins)
open CellLevel
noncomputable section
variable {A : Four.{0}} {Z : Pre (siteCat 4)} {v : AtThree.FullLabels A Z}

open FourNerve

namespace SingleIndex

theorem strict_span {X : Pre (theta 4)} (u : Presents X Z)
    (k : Outer.CompleteSegal X) (z : Rect.Multi.Top X) (s t : Chart Z) :
    ∃ (U : Four.{0}) (p : StrictMap U s.obj) (q : StrictMap U t.obj), CoversAll p ∧ CoversAll q := by
  have c := comparison s t
  let H := common u k z
  let m := PairedTower.build (sides s t) H c.middle
  exact ⟨m.total H (),((m.both H).leg 0).val (),((m.both H).leg 1).val (),
    m.projections H c () 0,m.projections H c () 1⟩

theorem recursive {X : Pre (theta 4)} (u : Presents X Z)
    (k : Outer.CompleteSegal X) (z : Rect.Multi.Top X) (s : Chart Z) : Recursive s.obj := by
  obtain ⟨t,r,_⟩ := reference u k z
  obtain ⟨_,_,_,p,q⟩ := strict_span u k z s t
  exact p.recursive_image (q.recursive r)

end SingleIndex

namespace ComponentComparison
variable {X : Pre (theta 4)} (c : ComponentComparison v) (u : Presents X Z)
    (k : Outer.CompleteSegal X) (z : Rect.Multi.Top X)
include c u k z

/-- Descent gives a second proof of recognition for the four-dimensional
pure site, using the simultaneous comparison of labellings. -/
theorem recursive : Recursive A :=
  SingleIndex.recursive u k z ⟨A,v,c⟩

theorem intrinsic : Intrinsic A := (c.recursive u k z).intrinsic

end ComponentComparison

namespace Sides
variable {J : Category.{0,0}} {R : Target J (siteCat 4)} {B : Sides R} (H : Common R)
    (c : B.Comparison)
include H c

theorem recursive (j a) : Recursive (B.obj j a) :=
  ((componentComparison_iff (v := (B.labelled j).mark a)).mpr
    ⟨c.obj a j,c.arrows j a,c.middle j a,c.top j a,c.separates j a⟩).recursive
      (H.presents a) (H.complete a) (H.top a)

/-- Only preservation of units under changes of index is required. -/
theorem inSource (j) (h : ∀ {a b} (f : J.Hom a b), StrictMap.Unital ((B.side j).res f)) :
    InSource (B.side j) := ⟨recursive H c j,h⟩

end Sides

end
end WeakUnits.Theta.Indexed
