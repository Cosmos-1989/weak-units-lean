module
public import WeakUnits.SelectedPaths

@[expose] public section

/-! # Computing both path faces of an arbitrary based planar globe -/
namespace WeakUnits.Rewriting.Computad
open Theta Site Collapse Interval Enriched Boundary
variable {P : Rules} {Z : Three P} (C : Computad Z)

open Theta.Strings Theta.Collapse.Wreath

theorem face₁_false : faces₁.face false = Strings.source (theta 3).pt := point_one rfl
theorem face₁_true : faces₁.face true = Strings.target (theta 3).pt := point_one rfl

theorem face₂_false : faces₂.face false = up (C := theta 3) (Strings.source (theta 2).pt) :=
  Hom.ext rfl (fun _ _ _ _ => point_one rfl)
theorem face₂_true : faces₂.face true = up (C := theta 3) (Strings.target (theta 2).pt) :=
  Hom.ext rfl (fun _ _ _ _ => point_one rfl)

theorem old_edge (p : C.Globe₂) (e : Bool) :
    C.second.old.has (C.two.res (faces₂.face e) p) := by
  let q : C.Face₂ ((Reduction.top 1).i.obj (topGlobe 1).obj) := C.two.res (faces₂.face e) p
  change Cell.count q.panel.base.total = 0
  apply (empty_plane q.panel).mpr
  intro i
  apply (Cell.zero_iff _).mpr
  exact (q.panel.string i).idle 0 (Nat.le_refl _)

noncomputable def edge₂ (p : C.Globe₂) (e : Bool) : C.graph.Globe₁ :=
  C.second.start.to.app (x := disk₁) ⟨_,C.old_edge p e⟩

theorem diagram_side (p : C.Globe₂) (e : Bool) :
    C.two.res (faces₂.face e) p = C.second.inc.app (x := disk₁) (C.edge₂ p e) :=
  congrArg Subtype.val (C.second.start.left (x := disk₁) ⟨_,C.old_edge p e⟩).symm

theorem edge₂_val (p : C.Globe₂) (e : Bool) :
    (C.edge₂ p e).total = if e then C.output p.principal else C.input p.principal := by
  have h : (C.edge₂ p e).total.word =
      if e then p.principal.val.dst else p.principal.val.src := p.panel.at_end e
  cases e
  · exact Incidence.Arrow.ext rfl rfl h
  exact Incidence.Arrow.ext rfl rfl h

theorem box_side (i : P.Box) (e) : C.edge₂ (C.letter₂ i) e = C.box_end i e :=
  Chain.single_ext ((C.edge₂_val _ e).trans (C.box_boundary _ e).symm)

theorem edge₂_word (p : C.Globe₂) (e) :
    (C.edge₂ p e).total.word = if e then p.principal.val.dst else p.principal.val.src :=
  p.panel.at_end e

end WeakUnits.Rewriting.Computad
