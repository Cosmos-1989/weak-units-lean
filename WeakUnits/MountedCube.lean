module
public import WeakUnits.SlotProducts

@[expose] public section

/-! # Inserting a cube into a lower product with an idle factor -/
namespace WeakUnits.Rewriting
open Cube Color
variable {P : Rules} {Z : Three P} {I J : Type} {A : Signature P.Edge}
    {C : Cube Z I} {x y : Cell P} {w : Slot}

theorem Axis.holes_path (d : Axis) (p q : Path (slots P A).rules)
    (h : d.Fits (Cell.ofPath p) (Cell.ofPath q)) :
    holes (d.path p q h).steps = holes p.steps ++ holes q.steps := by
  cases d
  · simp [path,Path.tensor]
  · exact holes_append _ _

theorem Slot.holes_idle (w : Slot) (p : Path (slots P A).rules) (q : Path P)
    (h : w.Fits (Cell.ofPath p) (Cell.ofPath ((ordinary P A).path q))) :
    holes (w.path p ((ordinary P A).path q) h).steps = holes p.steps := by
  rcases w with ⟨d,_|_⟩
  · exact (d.holes_path _ _ h).trans (by rw [Keep.old_holes,List.append_nil])
  · exact (d.holes_path _ _ h).trans (by rw [Keep.old_holes,List.nil_append])

namespace Slot

def Ok (w : Slot) (C : Cube Z I) (y : Cell P) :=
  w.Fits C.ctx.cell ((ordinary P (Z.arity C.rule)).fill.act y)

theorem ok_iff (w : Slot) (C : Cube Z I) (y : Cell P) (s : I → Bool) :
    w.Ok C y ↔ w.Fits (C.vertex s) y := by
  simp only [Ok,fits_iff,Fill.src_act,Fill.dst_act,src_vertex,dst_vertex]

theorem ok_side (w : Slot) (a : Action Z) (y : Cell P) (i : Bool) :
    w.Ok a y ↔ w.Fits (a.atSide i) y := w.ok_iff a y _

theorem Ok.side {a : Action Z} (h : w.Ok a y) (i : Bool) : w.Fits (a.atSide i) y :=
  (w.ok_side a y i).mp h

theorem Ok.vertex (h : w.Ok C y) (s : I → Bool) : w.Fits (C.vertex s) y :=
  (w.ok_iff C y s).mp h

theorem Ok.edge (h : w.Ok C y) (s : I → Bool) (i : I) : w.Ok (C.edge s i) y := by
  rw [ok_side w _ _ (s i),edge_incident]
  exact h.vertex s

theorem Ok.face (h : w.Ok C y) (s : I → Bool) (g : J → I) (inj : Function.Injective g) :
    w.Ok (C.face s g inj) y := by
  rw [ok_iff w _ _ (s ∘ g),vertex_face]
  exact h.vertex s

theorem idle_valid (h : w.Ok C y) :
    ∃ p, w.prod C.ctx.cell ((ordinary P (Z.arity C.rule)).fill.act y) = Cell.ofPath p ∧
      Linear p.steps := by
  obtain ⟨p,e,k⟩ := C.ctx.valid
  obtain ⟨q,rfl⟩ := y.rep
  unfold Ok at h
  rw [e,Fill.act_mk,Rename.fill_path] at h ⊢
  exact ⟨_,w.prod_mk p _ h,by unfold Linear; rw [w.holes_idle p q h]; exact k⟩

noncomputable def mount (w : Slot) (y : Cell P) (C : Cube Z I) : Cube Z I :=
  ⟨C.rule,by
    classical
    exact if h : w.Ok C y then ⟨_,idle_valid h⟩ else C.ctx⟩

theorem Ok.cell (h : w.Ok C y) :
    (w.mount y C).ctx.cell = w.prod C.ctx.cell ((ordinary P (Z.arity C.rule)).fill.act y) := by
  unfold mount
  simp only [dite_eq_left h]

theorem Ok.at_vertex (h : w.Ok C y) (s : I → Bool) :
    (w.mount y C).vertex s = w.prod (C.vertex s) y := by
  let F := Z.entry C.rule s
  change F.plug.act (w.mount y C).ctx.cell = _
  rw [h.cell,act_prod F.plug h,← Fill.act_comp,Keep.old_plug,Fill.act_unit]
  rfl

theorem Ok.at_edge {a : Action Z} (h : w.Ok a y) (i : Bool) :
    (w.mount y a).atSide i = w.prod (a.atSide i) y := h.at_vertex _

theorem Ok.marks (h : w.Ok C y) (s : I → Bool) :
    (w.mount y C).ctx.coloredCell (Z.entry (w.mount y C).rule s) =
      w.prod (C.ctx.coloredCell (Z.entry C.rule s)) ((paint P none).fill.act y) := by
  let F := Z.entry C.rule s
  change F.mark.act (w.mount y C).ctx.cell = _
  rw [h.cell,act_prod F.mark h,← Fill.act_comp,Keep.old_mark]
  rfl

theorem Ok.cut (h : w.Ok C y) (s : I → Bool) (g : J → I) (inj : Function.Injective g) :
    (w.mount y C).face s g inj = w.mount y (C.face s g inj) := by
  apply congrArg (Cube.mk (C.rule ∘ g))
  apply Context.ext
  change ((C.keep g inj).cut (Z.entry C.rule s)).act (w.mount y C).ctx.cell = _
  rw [h.cell,act_prod _ h,← Fill.act_comp,Keep.keeps_old]
  exact (h.face s g inj).cell.symm

theorem Ok.mounted_edge (h : w.Ok C y) (s : I → Bool) (i : I) :
    (w.mount y C).edge s i = w.mount y (C.edge s i) := h.cut s _ (point_inj i)

theorem Ok.swap {a b c d : Action Z} (h : w.Ok a y) (m : Swap a b c d) :
    Swap (w.mount y a) (w.mount y b) (w.mount y c) (w.mount y d) := by
  obtain ⟨S,rfl,rfl,rfl,rfl⟩ := m
  have t : w.Ok S y := by
    rw [ok_iff w _ _ (duo false false),← S.edge_incident _ false]
    exact h.side false
  exact ⟨w.mount y S,t.mounted_edge _ _,t.mounted_edge _ _,t.mounted_edge _ _,t.mounted_edge _ _⟩

end Slot
end WeakUnits.Rewriting
