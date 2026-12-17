module
public import WeakUnits.StrictThree

@[expose] public section

/-! # Evaluation of the enlarged two-computad in a target three-category -/
namespace WeakUnits.Rewriting
open Axis
variable {P : Rules} {Z : Three P} {M : Strict3 P.Edge}

namespace Strict3

/-- If the two layers agree along their common boundary and compose
correctly at each generator, they do so on every lower composite. -/
theorem layers (M : Strict3 P.Edge) (F G H : Algebra.Hom (free P) M.high)
    (endpt : ∀ i, M.t.app (F.app (Cell.box P i)) = M.s.app (G.app (Cell.box P i)))
    (value : ∀ i, M.top (F.app (Cell.box P i)) (G.app (Cell.box P i)) = H.app (Cell.box P i))
    (x : Cell P) : M.top (F.app x) (G.app x) = H.app x := by
  have matchAt (x : Cell P) : M.t.app (F.app x) = M.s.app (G.app x) :=
    (F.thenMap M.t).on_boxes (G.thenMap M.s) endpt x
  let U : Algebra.Hom (free P) M.high := {
    app := fun x => M.top (F.app x) (G.app x)
    src := fun x => (M.src_top (matchAt x)).trans (F.src x)
    dst := fun x => (M.dst_top (matchAt x)).trans (F.dst x)
    unit := fun x => by rw [F.unit,G.unit,M.pointwise_id]
    seq := fun x y h => by
      rw [F.seq x y h,G.seq x y h]
      exact (M.interchange vertical
        (show M.high.fits _ (F.app x) (F.app y) from fun _ => by rw [F.dst,F.src,h])
        (matchAt x) (matchAt y)).symm
    tensor := fun x y => by
      rw [F.tensor,G.tensor]
      exact (M.interchange horizontal (fun e => nomatch e) (matchAt x) (matchAt y)).symm }
  exact U.on_boxes H value x

end Strict3

structure Assign3 (Z : Three P) (M : Strict3 P.Edge) where
  low : Assignment P M.low
  gen : Z.shape.Box → M.high.hom
  src : ∀ z, M.s.app (gen z) = low.value (Cell.ofPath ((Z.side false).insert z))
  dst : ∀ z, M.t.app (gen z) = low.value (Cell.ofPath ((Z.side true).insert z))

namespace Assign3
variable (F : Assign3 Z M)

theorem start (z : Z.shape.Box) : M.high.src (F.gen z) = Z.shape.input z := by
  rw [← M.s.src,F.src,F.low.extends_value.source,Cell.src_mk,(Z.side false).src]

theorem stop (z : Z.shape.Box) : M.high.dst (F.gen z) = Z.shape.output z := by
  rw [← M.s.dst,F.src,F.low.extends_value.target,Cell.dst_mk,(Z.side false).dst]

def bar : Assignment Z.enlarged M.high where
  gen := Sum.elim F.gen (fun i => M.e.app (F.low.gen i))
  src := by
    rintro (z|a)
    · exact F.start z
    exact (M.e.src _).trans (F.low.src a)
  dst := by
    rintro (z|a)
    · exact F.stop z
    exact (M.e.dst _).trans (F.low.dst a)

theorem old (x : Cell P) :
    F.bar.value ((ordinary P Z.shape).fill.act x) = M.e.app (F.low.value x) := by
  refine ((ordinary P Z.shape).fill.hom.thenMap F.bar.hom).on_boxes
    (F.low.hom.thenMap M.e) ?_ x
  intro i
  change F.bar.value ((ordinary P Z.shape).fill.act (Cell.box P i)) =
    M.e.app (F.low.value (Cell.box P i))
  rw [Fill.box,F.low.extends_value.box]
  exact F.bar.extends_value.box (.inr i)

theorem source (x : Cell Z.enlarged) :
    M.s.app (F.bar.value x) = F.low.value ((Z.side false).plug.act x) := by
  refine (F.bar.hom.thenMap M.s).on_boxes ((Z.side false).plug.hom.thenMap F.low.hom) ?_ x
  intro i
  change M.s.app (F.bar.value (Cell.box _ i)) = F.low.value ((Z.side false).plug.act (Cell.box _ i))
  rw [F.bar.extends_value.box,Fill.box]
  rcases i with (z|a)
  · exact F.src _
  exact (M.se _).trans (F.low.extends_value.box a).symm

theorem target (x : Cell Z.enlarged) :
    M.t.app (F.bar.value x) = F.low.value ((Z.side true).plug.act x) := by
  refine (F.bar.hom.thenMap M.t).on_boxes ((Z.side true).plug.hom.thenMap F.low.hom) ?_ x
  intro i
  change M.t.app (F.bar.value (Cell.box _ i)) = F.low.value ((Z.side true).plug.act (Cell.box _ i))
  rw [F.bar.extends_value.box,Fill.box]
  rcases i with (z|a)
  · exact F.dst _
  exact (M.te _).trans (F.low.extends_value.box a).symm

noncomputable def step (a : Action Z) := F.bar.value a.flat

theorem step_src (a : Action Z) : M.s.app (F.step a) = F.low.value (a.atSide false) := by
  rw [step,F.source,Cube.constant_vertex]; rfl

theorem step_dst (a : Action Z) : M.t.app (F.step a) = F.low.value (a.atSide true) := by
  rw [step,F.target,Cube.constant_vertex]; rfl

theorem step_atom (z : Z.shape.Box) : F.step (Cube.atom Z z) = F.gen z := by
  rw [step,Cube.atom_flat,F.bar.extends_value.box]; rfl

end Assign3
end WeakUnits.Rewriting
