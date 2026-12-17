module
public import WeakUnits.GlobeEnds

@[expose] public section

/-! # The attaching sides are the prescribed paths and diagrams

The statements are on Θ₄, after transporting the attachments through
the truncation adjunctions. Repeated sides and labels are permitted.
-/
namespace WeakUnits.Theta
open Site
variable {n : Nat} {L H : SetPre (theta n)} {I : Type} {z w : (theta n).Obj}

noncomputable def NerveStep.side (s : NerveStep L H I w)
    (d : GlobeFaces (Support.thetaSystem n) z w) (i : I) (e : Bool) : L.obj z :=
  (s.boundary i).app ⟨d.face e,((Support.thetaSystem n).proper_iff _).mpr (d.misses e)⟩

theorem NerveStep.on_side (s : NerveStep L H I w)
    (d : GlobeFaces (Support.thetaSystem n) z w) (i : I) (e : Bool)
    {x} (f : (theta n).hom x z) :
    (s.boundary i).app ((d.leg e).app f) = L.res f (s.side d i e) :=
  (s.boundary i).natural f ⟨d.face e,((Support.thetaSystem n).proper_iff _).mpr (d.misses e)⟩

end WeakUnits.Theta

namespace WeakUnits.Rewriting.Computad
open Theta Collapse Interval Cube Enriched Boundary
variable {P : Rules} {Z : Three P} (C : Computad Z)

theorem edge_ends (i : P.Edge) (e : Bool) :
    C.first.side faces₁ i e = if e then C.graph.dst i else C.graph.src i := by
  let a : C.graph.Obj := C.first.side faces₁ i e
  have t : Chain.point C.graph.paths a 0 =
      (C.graph.letter₁ i).res (m := 0) (Hom.outer (GlobeFaces.endMap e)) :=
    C.first.commutes i (faces₁.face e) (((Support.thetaSystem 4).proper_iff _).mpr (faces₁.misses e))
  have h := (congrArg (fun p : Chain C.graph.paths 0 => p.total.src) t).trans
    ((C.graph.letter₁ i).at_end e)
  rw [C.graph.letter₁_val] at h
  exact h

noncomputable def box_end (i : P.Box) (e : Bool) : C.graph.Globe₁ :=
  C.second.side faces₂ i e

theorem box_boundary (i : P.Box) (e : Bool) :
    (C.box_end i e).total = if e then C.output (C.letter₂ i).principal
      else C.input (C.letter₂ i).principal := by
  let p := C.letter₂ i
  have h : (C.box_end i e).total.word =
      if e then p.principal.val.dst else p.principal.val.src :=
    p.panel.at_end e
  cases e
  · exact Incidence.Arrow.ext rfl rfl h
  exact Incidence.Arrow.ext rfl rfl h

theorem box_words (i : P.Box) (e : Bool) :
    (C.box_end i e).total.word = if e then P.output i else P.input i := by
  rw [C.box_boundary]
  cases e
  · change (C.letter₂ i).principal.val.src = P.input i
    rw [C.letter₂_val]
    exact Path.src_box _ _
  change (C.letter₂ i).principal.val.dst = P.output i
  rw [C.letter₂_val]
  exact Path.dst_box _ _

noncomputable def cube_end (i : Z.shape.Box) (e : Bool) : C.Globe₂ :=
  C.third.side faces₃ i e

theorem cube_boundary (i : Z.shape.Box) (e : Bool) :
    (C.cube_end i e).principal.val = Cell.ofPath ((Z.side e).insert i) := by
  let p := C.letter₃ i
  have h : (C.cube_end i e).principal.val =
      if e then p.principal.val.dst else p.principal.val.src :=
    ((threeSource Z).total (p.sheet.pull ((GlobeFaces.highest 2).face e)).down).trans
      (p.sheet.at_end e)
  rw [h,show p.principal.val = _ from C.letter₃_val i]
  cases e <;> exact atom_side _ _ _

theorem cube_vertices (i : Z.shape.Box) (e : Bool) :
    (C.cube_end i e).src = (C.letter₃ i).src ∧ (C.cube_end i e).dst = (C.letter₃ i).dst :=
  ⟨rfl,rfl⟩

end WeakUnits.Rewriting.Computad
