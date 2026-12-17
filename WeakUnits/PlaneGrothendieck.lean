module
public import WeakUnits.PanelMaps
public import WeakUnits.ThinIso

@[expose] public section

/-! # The Grothendieck description of actual planar subdivisions

Objects retain the shape and every labelled interval. An arrow is an
active shape map whose restriction is the given source label.
-/
namespace WeakUnits.Interval.Stack.Over
open Theta Pasting CutMaps Words Cutting
variable {C G : Type} {M : Model G C} {K : Book M} {A B : Category C} {a : C}
    {T : Stack A B} (L : Length B) (H : Attached K A) (V : Lower K B)

theorem refine_iff (p q : Over T a) :
    p.Refines q ↔ ∃ e : Column.Refines p.base q.base,
      (Column.assembly L T H V a).Allows H (b := p.base) (c := q.base)
        p.columns q.columns e := by
  constructor
  · rintro ⟨f,u,k⟩
    let e := lower u k
    obtain ⟨t,w⟩ := recovers L u k e
    have y := (active_iff (f := t)).mp (w.symm ▸ u)
    exact ⟨e,((matches_iff L H V y).mp (w.symm ▸ k)).allows⟩
  rintro ⟨e,h⟩
  obtain ⟨f,u,t⟩ := h.arrows
  exact ⟨lift (p := p) (q := q) (e := e) f,active_iff.mpr u,
    (matches_iff L H V u).mpr t⟩

noncomputable def iso (T : Stack A B) (a : C) :
    OrderIso (all T a) (Column.assembly L T H V a).Bundle where
  to p := (Column.assembly L T H V a).pack H ⟨base p,columns p⟩
  reflect p q := refine_iff L H V p q
  inj := by
    intro p q e
    change Over T a at p q
    have t : (⟨p.base,p.columns⟩ : Σ b, Strands A (a := a) (B := B) b) =
        ⟨q.base,q.columns⟩ := (Column.assembly L T H V a).pack_inj H e
    exact p.assembled.symm.trans ((congrArg (fun w : Σ b, Strands A (a := a) (B := B) b =>
      assemble T w.2) t).trans q.assembled)
  onto := by
    intro u
    obtain ⟨⟨b,v⟩,rfl⟩ := (Column.assembly L T H V a).pack_onto H u
    exact ⟨assemble T (b := b) v,
      congrArg ((Column.assembly L T H V a).pack H) (read_assemble (T := T) v)⟩

theorem unique (D : Grid A B) {p q : Over T a} {f g : Hom p.shape q.shape}
    (h : (Support.thetaSystem 2).active f) (k : (Support.thetaSystem 2).active g)
    (r : q.label.pull f = p.label) (s : q.label.pull g = p.label) : f = g :=
  Label.unique D q.basePos q.live h k (r.trans s.symm)

end WeakUnits.Interval.Stack.Over

namespace WeakUnits.Rewriting
open Interval Interval.Stack CutMaps
variable {P : Rules}

theorem planeLower (P : Rules) : Lower (planeBook P) (free P).row :=
  ⟨fun _ => rfl,fun a b _ => pair_plane a b⟩

noncomputable def planeAssembly (a : Cell P) :=
  Column.assembly (planeWidth P) (free P).stack (attached₂ P) (planeLower P) a

noncomputable def planeGrothendieck (a : Cell P) :
    OrderIso (Over.all (free P).stack a) (planeAssembly a).Bundle :=
  Over.iso (planeWidth P) (attached₂ P) (planeLower P) _ _

end WeakUnits.Rewriting
