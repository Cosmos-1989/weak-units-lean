module
public import WeakUnits.StepLabelling

@[expose] public section

/-! # Reading generators on the common four-dimensional site -/
namespace WeakUnits.Rewriting.Computad
open Theta Site Collapse Interval Enriched Boundary
variable {P : Rules} {Z : Three P} (C : Computad Z)

theorem disk₃_counit : (Reduction.top 3).counit (topGlobe 3).obj =
    (theta 3).unit (topGlobe 3).obj := by
  refine Hom.ext rfl (fun i j h k => ?_)
  obtain rfl := cross_id k
  refine Hom.ext rfl (fun i j h k => ?_)
  obtain rfl := cross_id k
  exact Hom.ext rfl (fun _ _ _ _ => rfl)

theorem disk₂_counit : (Reduction.top 2).toLower
    ((Reduction.top 3).counit ((Reduction.top 2).i.obj (topGlobe 2).obj)) =
    (theta 2).unit (topGlobe 2).obj := by
  refine Hom.ext rfl (fun i j h k => ?_)
  obtain rfl := cross_id k
  exact Hom.ext rfl (fun _ _ _ _ => rfl)

theorem disk₁_counit : (Reduction.top 1).toLower ((Reduction.top 2).toLower
    ((Reduction.top 3).counit ((Reduction.top 2).i.obj ((Reduction.top 1).i.obj (topGlobe 1).obj)))) =
    (theta 1).unit (topGlobe 1).obj := Hom.ext rfl (fun _ _ _ _ => rfl)

theorem edge_generator (i : P.Edge) : C.first.generator i = C.graph.letter₁ i :=
  (congrArg (fun f : (theta 1).hom (topGlobe 1).obj (topGlobe 1).obj => C.graph.nerve₁.res f (C.graph.letter₁ i)) disk₁_counit).trans
    (C.graph.nerve₁.ident _)

theorem box_generator (i : P.Box) : C.second.generator i = C.letter₂ i :=
  (congrArg (fun f => C.nerve₂.res f (C.letter₂ i)) disk₂_counit).trans (C.nerve₂.ident _)

theorem cube_generator (i : Z.shape.Box) : C.third.generator i = C.letter₃ i :=
  (congrArg (fun f => C.nerve₃.res f (C.letter₃ i)) disk₃_counit).trans (C.nerve₃.ident _)

noncomputable def downstairs {X : Pre (theta 4)} (p : NatMap C.three (X.level 0)) :
    Transform C.nerve₃.const (X.pull (Reduction.top 3).i) :=
  (Reduction.top 3).restrict (F := C.nerve₃.const) p.fromVertices

theorem on_disks {X : Pre (theta 4)} (p : NatMap C.three (X.level 0)) (a : C.Globe₃) :
    ((C.downstairs p).val (topGlobe 3).obj).app (m := 0) a = p.app (x := disk₃) a := by
  change (X.obj disk₃).constant
    (p.app (x := disk₃) (C.nerve₃.res ((Reduction.top 3).counit (topGlobe 3).obj) a)) 0 = _
  erw [disk₃_counit,C.nerve₃.ident]
  exact (X.obj disk₃).constant_zero _

end WeakUnits.Rewriting.Computad
