module
public import WeakUnits.SheetMaps

@[expose] public section

/-! # The Grothendieck description of actual spatial subdivisions

The active shape map over each comparison, including all its repeated
top vertices, is determined by the labels. This justifies the use of
thin categories on the two sides.
-/
namespace WeakUnits.Rewriting
open Interval Theta Stack CutMaps Cutting Strict3
variable {P : Rules} {Z : Three P} {a : Cell3 Z}

abbrev Spatial (a : Cell3 Z) := (strict Z).Presentation a

namespace Spatial
open Strict3.Presentation
variable {p q : Spatial a} {e : p.base.Refines q.base} {d : Maps p q e}

theorem evaluates (h : Roof.Active d) :
    (spaceAssembly a).Evaluates (attached₃ Z) (b := p.base) (c := q.base) p.columns q.columns e d
      (fun i => ((q.label.pull (Roof.rise d)).side i.1).string i.2) := by
  apply Assembly.evaluates_of_parts
  · exact actual_total h
  · exact Sheet.actual_parts q.label d
  exact h

theorem matches_iff (h : Roof.Active d) :
    q.label.pull (Roof.rise d) = p.label ↔
      (spaceAssembly a).Tracks (attached₃ Z) (b := p.base) (c := q.base)
        p.columns q.columns e d := by
  refine Iff.trans ?_ (evaluates h).tracks
  constructor
  · intro k i
    exact congrArg (fun z => (Sheet.side z i.1).string i.2) k.symm
  intro g
  exact by_strings (p := p) (actual_base h) (fun i => (g i).symm)

theorem refine_iff (p q : Spatial a) :
    p.Refines q ↔ ∃ e : p.base.Refines q.base,
      (spaceAssembly a).Allows (attached₃ Z) (b := p.base) (c := q.base) p.columns q.columns e := by
  constructor
  · rintro ⟨f,h,k⟩
    let e := lower h k
    obtain ⟨t,w⟩ := recovers (spaceGrid Z) h k e
    have v := Roof.active_routes (u := t) (w.symm ▸ h)
    exact ⟨e,((matches_iff (d := t) v).mp (w.symm ▸ k)).allows⟩
  rintro ⟨e,h⟩
  obtain ⟨f,u,t⟩ := h.arrows
  let r : Maps p q e := f
  exact ⟨Roof.rise r,Roof.active_rise e.active u,(matches_iff (d := r) u).mpr t⟩

theorem unique {f g : Hom p.shape q.shape}
    (u : (Support.thetaSystem 3).active f) (v : (Support.thetaSystem 3).active g)
    (h : q.label.pull f = p.label) (k : q.label.pull g = p.label) : f = g := by
  let e := lower u h
  obtain ⟨t,w⟩ := recovers (spaceGrid Z) u h e
  obtain ⟨r,z⟩ := recovers (spaceGrid Z) v k e
  have x := (matches_iff (d := t) (Roof.active_routes (u := t) (w.symm ▸ u))).mp (w.symm ▸ h)
  have y := (matches_iff (d := r) (Roof.active_routes (u := r) (z.symm ▸ v))).mp (z.symm ▸ k)
  have same : t = r := x.unique y
  exact w.symm.trans ((congrArg Roof.rise same).trans z)

end Spatial

noncomputable def spaceGrothendieck (a : Cell3 Z) :
    OrderIso (Strict3.Presentation.all (strict Z) a) (spaceAssembly a).Bundle where
  to p := (spaceAssembly a).pack (attached₃ Z)
    ⟨Strict3.Presentation.base p,Strict3.Presentation.columns p⟩
  reflect := Spatial.refine_iff
  inj := by
    intro p q e
    change Spatial a at p q
    have t : (⟨p.base,p.columns⟩ : Σ b, Strict3.Presentation.Entries (strict Z) (a := a) b) =
        ⟨q.base,q.columns⟩ := (spaceAssembly a).pack_inj (attached₃ Z) e
    exact p.assembled.symm.trans ((congrArg
      (fun w : Σ b, Strict3.Presentation.Entries (strict Z) (a := a) b =>
        Strict3.Presentation.assemble w.2) t).trans q.assembled)
  onto := by
    intro u
    obtain ⟨⟨b,v⟩,rfl⟩ := (spaceAssembly a).pack_onto (attached₃ Z) u
    exact ⟨Strict3.Presentation.assemble (M := strict Z) (b := b) v,
      congrArg ((spaceAssembly a).pack (attached₃ Z))
        (Strict3.Presentation.read_assemble (M := strict Z) (b := b) v)⟩

end WeakUnits.Rewriting
