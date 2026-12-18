module
public import WeakUnits.MappedRepresentative

@[expose] public section

/-! # Compatibility on the three lower globe labels and on the component over each prescribed boundary -/
namespace WeakUnits.Rewriting.Construction
open Theta Site Collapse Interval Enriched Boundary Computad NerveStep
variable {X Y Z : Pre (theta 4)}
    {A : Paths X} {A' : Paths Y} {A'' : Paths Z}
    {B : Plane A} {B' : Plane A'} {B'' : Plane A''}
noncomputable section

open Cells Computad.Ambient Theta.Positive
namespace Representative
variable {U : Representative X} {V : Representative Y} {W : Representative Z}
    {x : (theta 4).Obj} {m : Nat}

namespace Morphism
variable (p : Morphism U V) (q : Morphism V W)

theorem lower_label (l : (height 4).low x) (t : U.grids.Grid x)
    (v : (X.obj x).obj 0) (e : U.Corresponds t.val v) :
    (p.target.val x).app ((U.labelling.val x).app (m := 0) t) =
      (V.labelling.val x).app (m := 0) ((p.positive.val x).app (m := 0) t) :=
  (congrArg (p.target.val x).app (U.value l t v e)).trans
    (V.value l _ _ (p.corresponds e)).symm

theorem lower_at (l : (height 4).low x) (t : U.grids.Grid x) (s : V.grids.Grid x)
    (v : (X.obj x).obj 0) (e : U.Corresponds t.val v) (h : p.nerveMap.app t.val = s.val) :
    (p.target.val x).app ((U.labelling.val x).app (m := 0) t) =
      (V.labelling.val x).app (m := 0) s :=
  (p.lower_label l t v e).trans (congrArg ((V.labelling.val x).app (m := 0)) (Subtype.ext h))

theorem fixed_top (a : V.D.Frame) (c : V.model.four.X a) {v : (Y.obj disk₄).obj 0}
    (e : V.Corresponds (x := disk₄) (V.D.tile c) v) :
    Outer.Same (W := site 0) (X := T₃ Y) (E₃ Y) v (V.cmp₄.label c) := by
  obtain ⟨s,h,rfl⟩ := e
  have w : V.OnFrame a s := by
    intro i
    rw [h]
    exact V.D.tile_face c i
  obtain ⟨t,_,_,z⟩ := V.on_frame a s w
  have u := (V.agrees₄ a t c).mp ⟨s,h,z⟩
  rw [z]
  exact V.rel_of_cls (u.symm.trans (V.realizes_vertex a c).symm)

theorem top_label (a : U.D.Frame) (t : U.model.four.X a) :
    Outer.Same (W := site 0) (X := T₃ Y) (E₃ Y)
      ((p.target.val disk₄).app (U.cmp₄.label t)) (V.cmp₄.label (p.strict.four.val a t)) := by
  have c := (U.agrees₄ a ((U.sectionMap a).app (m := 0) t) t).mpr (U.realizes_vertex a t).symm
  exact fixed_top _ _ (p.corresponds c)

theorem above : U.Above V p.target p.strict where
  points t := p.lower_at Tower.low₀ ⟨_,U.D.point t⟩
    ⟨_,V.D.point (p.strict.obj t)⟩ _ (U.agrees₀ t) (p.transfer.point_map t)
  edges _ t := p.lower_at Tower.low₁ ⟨_,U.D.edge t⟩
    ⟨_,V.D.edge (p.strict.one.val _ t)⟩ _ (U.agrees₁ t) (p.transfer.path_map (x := disk₁) t.path)
  diagrams _ t := p.lower_at Tower.low₂ ⟨_,U.D.plane t⟩
    ⟨_,V.D.plane (p.strict.two.val _ t)⟩ _ (U.agrees₂ t) (p.transfer.grid_map (x := disk₂) t.grid)
  changes _ t := p.lower_label Tower.low₃ ⟨_,U.D.cube t⟩ _ (U.agrees₃ t)
  cells := p.top_label
end Morphism
end Representative
end
end WeakUnits.Rewriting.Construction
