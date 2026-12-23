module
public import WeakUnits.PureCoskeleton

@[expose] public section

/-! # The lower rim and the two strict sections assembled from their common core -/
namespace WeakUnits.Theta.Positive.PureSite
open Site Strings Collapse Rect
open Pasting (Arrow Simp Map TrivialFibration KanObject HEquiv)
noncomputable section
variable {n : Nat} {x y z : (theta n).Obj}


namespace Matching
open Pasting.Arc (atEnd Joins Covers Separates)
variable {a b c : (siteCat n).Obj}

variable {D E F : Data n}

structure Good (D : Data n) : Prop where
  segal : SegalFibrant (system n) D.Y
  lower : (bound n).StrictBelow D.R
  strict : ∀ j, StrictSegal (system n) (D.A j)

abbrev Inputs (D : Data n) (c : (siteCat n).Obj) :=
  Label ((system n).core c) (middle D)

structure Frame (s : Inputs D c) where
  rim : Rim D c
  cells : Cells D c
  base : ∀ {a} (f : (siteCat n).hom a c) g, (bound n).move f rim = (s.val f g).rim
  side : ∀ {a} (f : (siteCat n).hom a c) g j, (D.A j).res f (cells j) = (s.val f g).cells j

theorem frame (k : Good D) (r : c ≠ (siteCat n).pt) (s : Inputs D c) :
    Nonempty (Frame s) := by
  obtain ⟨u,b⟩ := Restricted.realize r (s.post (rims D)) k.lower
  have sides (j) := (k.strict j c).onto (s.post (projection D j))
  let t j := Classical.choose (sides j)
  exact ⟨⟨u,fun j => (t j).point,b,fun f g j =>
    ((t j).repr f).trans (Label.at_eq (Classical.choose_spec (sides j)) f g)⟩⟩

namespace Frame
variable {s : Inputs D c} (t : Frame s)

include t in
theorem faces (k : Good D) (r : c ≠ (siteCat n).pt) : Faces t.rim t.cells := by
  intro j
  apply Restricted.ext r (fun x _ => k.strict j x)
  intro a f g
  have h := ((bound n).unitAt (D.A j)).natural f (t.cells j)
  refine h.symm.trans ?_
  rw [t.side f g j]
  exact ((s.val f g).faces j).trans (congrArg (fun x => Label.post x (D.leg j)) (t.base f g).symm)

theorem rim_ends (h : Faces t.rim t.cells) (f : (siteCat n).hom a c) (k : low n a) :
    Runs (marked D t.cells) f (lower (t.rim.post D.path) f k) := by
  intro j
  exact (D.ends _ j).trans ((congrArg (D.mark j).app
    (Label.at_eq (h j) f ((bound n).source f k)).symm).trans ((D.mark j).natural f _))

theorem coupled (i : Port c) :
    Matched (marked D t.cells) (t.rim.post D.path) i.val := by
  have g := (system n).coreAt i.property (peak_globe n)
  let u := s.val i.val g
  have x (j) : marked D u.cells j = (D.Y.act i.val).app (marked D t.cells j) :=
    (congrArg (D.mark j).app (t.side _ g j).symm).trans ((D.mark j).natural _ _)
  obtain ⟨q,l,v,b⟩ := u.link
  refine ⟨q,?_,?_⟩
  · intro j
    rcases (show j = 0 ∨ j = 1 from by omega) with rfl|rfl
    · exact l.trans (x 0)
    exact v.trans (x 1)
  intro a f h
  exact (Label.at_eq b f ((bound n).source f h)).trans
    (congrArg D.path.app (Label.at_eq (t.base _ g).symm f ((bound n).source f h)))

end Frame
end Matching

end
end WeakUnits.Theta.Positive.PureSite
