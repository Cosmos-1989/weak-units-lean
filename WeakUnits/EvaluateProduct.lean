module
public import WeakUnits.EvaluateThree

@[expose] public section

/-! # Evaluation preserves the lower products -/
namespace WeakUnits.Rewriting
open Axis Cube

variable {P : Rules} {Z : Three P} {M : Strict3 P.Edge} {I : Type} {d : Axis}
    {x y z : Cell P} {l : Steps3 Z} {C : Cube Z I} {w : Slot}

theorem Slot.Ok.flat (h : w.Ok C y) :
    (w.mount y C).flat = w.prod C.flat ((ordinary P Z.shape).fill.act y) := by
  let F := (Z.bar C.rule).onHoles.fill
  have a : (ordinary P (Z.arity C.rule)).fill.comp F =
      (ordinary P Z.shape).fill := Fill.ext fun _ => F.path_box _
  change F.act (w.mount y C).ctx.cell = _
  rw [h.cell,Slot.act_prod F h,← Fill.act_comp,a]; rfl

theorem Slot.Ok.fit_flat (h : w.Ok C y) :
    w.Fits C.flat ((ordinary P Z.shape).fill.act y) := by
  simpa only [Slot.fits_iff,src_flat,dst_flat,Fill.src_act,Fill.dst_act,src_vertex,dst_vertex]
    using h.vertex zero

def Slot.op {E : Type} (w : Slot) (A : Algebra E) (a b : A.hom) :=
  if w.second then A.prod w.axis b a else A.prod w.axis a b

theorem Slot.hom {A : Algebra P.Edge} (G : Algebra.Hom (free P) A) (h : w.Fits x y) :
    G.app (w.prod x y) = w.op A (G.app x) (G.app y) := by
  rcases w with ⟨d,_|_⟩
  · exact G.map_product (d := d) (x := x) (y := y) h
  exact G.map_product (d := d) (x := y) (y := x) h

namespace Assign3
variable (F : Assign3 Z M) {a : Action Z}

theorem value_fit {u v : Cell3 Z} (h : d.Fits u.src v.src) :
    M.high.fits d (F.value u) (F.value v) := by
  intro e
  rw [← M.s.src,← M.s.dst,F.value_src,F.value_src,F.low.extends_value.source,
    F.low.extends_value.target]
  exact h.first e

theorem step_mount (h : w.Ok a y) :
    F.step (w.mount y a) = w.op M.high (F.step a) (M.e.app (F.low.value y)) := by
  rw [step,h.flat,← F.old]
  exact Slot.hom F.bar.hom h.fit_flat

theorem eval_mount (e : w.Fits x y) (r : Run3 x l z) :
    F.eval (w.carry y l) (w.prod z y) =
      w.op M.high (F.eval l z) (M.e.app (F.low.value y)) := by
  induction r with
  | nil => exact Slot.hom (F.low.hom.thenMap M.e) e
  | @cons x z a l t r ih =>
    subst x
    have ok := (w.ok_side a y false).mpr e
    have k := (F.step_dst a).trans (F.endpoints r).1.symm
    change M.top (F.step (w.mount y a)) (F.eval (w.carry y l) (w.prod z y)) = _
    rw [F.step_mount ok,ih (ok.side true),eval_cons]
    have y' : M.t.app (M.e.app (F.low.value y)) = M.s.app (M.e.app (F.low.value y)) :=
      (M.te _).trans (M.se _).symm
    rcases w with ⟨d,_|_⟩
    · have m : M.high.fits d (F.step a) (M.e.app (F.low.value y)) := by
        intro u
        rw [← M.s.dst,F.step_src,M.e.src,F.low.extends_value.source,F.low.extends_value.target]
        exact (show d.Fits (a.atSide false) y from e).first u
      exact (M.interchange d m k y').symm.trans (by rw [M.top_id]; rfl)
    · have m : M.high.fits d (M.e.app (F.low.value y)) (F.step a) := by
        intro u
        rw [← M.s.src,F.step_src,M.e.dst,F.low.extends_value.source,F.low.extends_value.target]
        exact (show d.Fits y (a.atSide false) from e).first u
      exact (M.interchange d m y' k).symm.trans (by rw [M.top_id]; rfl)

theorem value_lower {a b : Cell3 Z} (h : d.Fits a.src b.src) :
    F.value (d.lower a b) = M.high.prod d (F.value a) (F.value b) := by
  have it := M.prod_top (F.value_fit h)
  rw [F.value_src,F.value_dst] at it
  obtain ⟨p,rfl⟩ := a.rep
  obtain ⟨q,rfl⟩ := b.rep
  rw [lower_mk _ _ _ h,it]
  have m : d.Fits p.src q.src := h
  have n := (m.replace p.runs.parallel (.refl _)).right
  have u := F.append (m.left.run p.runs) (n.run q.runs)
  rw [F.eval_mount m.left p.runs,F.eval_mount n q.runs] at u
  exact u

noncomputable def hom : Algebra.Hom (threeAlgebra Z) M.high where
  app := F.value
  src u := by
    change Cell3 Z at u
    rw [← M.s.src,F.value_src,F.low.extends_value.source]; rfl
  dst u := by
    change Cell3 Z at u
    rw [← M.s.dst,F.value_src,F.low.extends_value.target]; rfl
  unit x := (congrArg M.e.app (F.low.extends_value.unit x)).trans (M.e.unit x)
  seq a b h := F.value_lower (d := vertical) (a := a) (b := b) h
  tensor a b := F.value_lower (hfit a b)

end Assign3
end WeakUnits.Rewriting
