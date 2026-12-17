module
public import WeakUnits.FlatProducts

@[expose] public section

/-! # Old and new letters, and the two boundary evaluations -/
namespace WeakUnits.Rewriting
open Cube
variable {P : Rules} {Z : Three P} {I : Type}

namespace Cube

noncomputable def idle (Z : Three P) (x : Cell P) : Cube Z Empty :=
  ⟨Empty.elim,⟨(ordinary P _).fill.act x,by
    obtain ⟨p,rfl⟩ := x.rep
    rw [Fill.act_mk,Rename.fill_path]
    exact ⟨_,rfl,by unfold Linear; rw [Keep.old_holes]; exact ⟨.nil,fun i => nomatch i⟩⟩⟩⟩

theorem idle_flat (Z : Three P) (x : Cell P) :
    (idle Z x).flat = (ordinary P Z.shape).fill.act x := by
  let F := (Z.bar (idle Z x).rule).onHoles.fill
  have h : (ordinary P (Z.arity (idle Z x).rule)).fill.comp F =
      (ordinary P Z.shape).fill := Fill.ext fun a => F.path_box _
  change F.act ((ordinary P (Z.arity (idle Z x).rule)).fill.act x) = _
  rw [← Fill.act_comp,h]

theorem idle_vertex (Z : Three P) (x : Cell P) (s : Empty → Bool) :
    (idle Z x).vertex s = x := by
  let r := (idle Z x).rule
  change (Z.entry r s).plug.act ((ordinary P (Z.arity r)).fill.act x) = x
  rw [← Fill.act_comp,Keep.old_plug,Fill.act_unit]

theorem idle_eval (Z : Three P) (x : Cell P) :
    (idle Z x).eval = Cell3.id x := by
  rw [eval_path _ (p := []) ⟨.nil,fun i => nomatch i⟩]
  exact Cell3.eq.mpr ⟨idle_vertex Z x _,Exchange3.refl []⟩

def atom (Z : Three P) (z : Z.shape.Box) : Action Z :=
  ⟨fun _ => z,Context.ofPath (Path.box _ (.inl ())) (by
    change Enumerates [()]
    exact ⟨by simp,fun _ => List.mem_cons_self⟩)⟩

theorem atom_flat (Z : Three P) (z : Z.shape.Box) :
    (atom Z z).flat = Cell.box Z.enlarged (.inl z) := by
  let A := Z.arity (atom Z z).rule
  change (Z.bar (atom Z z).rule).onHoles.fill.act
    (Cell.ofPath (Path.box (slots P A).rules (.inl ()))) = _
  rw [Fill.act_mk,Fill.path_box]; rfl

theorem atom_side (Z : Three P) (z : Z.shape.Box) (i : Bool) :
    (atom Z z).atSide i = Cell.ofPath ((Z.side i).insert z) := by
  let A := Z.arity (atom Z z).rule
  change (Z.entry (atom Z z).rule (fun _ => i)).plug.act
    (Cell.ofPath (Path.box (slots P A).rules (.inl ()))) = _
  rw [Fill.act_mk,Fill.path_box]; rfl

theorem eval_action (a : Action Z) : a.eval = Cell3.single a := by
  rw [eval_path _ (p := [()]) ⟨by simp,fun _ => List.mem_cons_self⟩]
  refine Cell3.eq.mpr ⟨rfl,?_⟩
  change Exchange3 [a.edge zero ()] [a]
  rw [action_edge]; exact .refl _

theorem constant_vertex (C : Cube Z I) (i : Bool) :
    (Z.side i).plug.act C.flat = C.vertex (fun _ => i) := by
  have h : (Z.bar C.rule).onHoles.fill.comp (Z.side i).plug =
      (Z.entry C.rule (fun _ => i)).plug := by
    apply Fill.ext
    rintro (j|b) <;> exact (Z.side i).plug.path_box _
  rw [flat,← Fill.act_comp,h]; rfl

end Cube

theorem raise_old (Z : Three P) (x : Cell P) :
    (raiseArrow ((ordinary P Z.shape).fill.act x)).val = Cell3.id x := by
  rw [← idle_flat,raise_flat,idle_eval]

theorem raise_new (Z : Three P) (z : Z.shape.Box) :
    (raiseArrow (Z := Z) (Cell.box Z.enlarged (.inl z))).val = Cell3.single (atom Z z) := by
  rw [← atom_flat,raise_flat,eval_action]

theorem raise_src (x : Cell Z.enlarged) : (raiseArrow x).val.src = (Z.side false).plug.act x := by
  obtain ⟨_,C,rfl⟩ := Cube.generate x
  rw [raise_flat,src_eval,constant_vertex]; rfl

theorem raise_dst (x : Cell Z.enlarged) : (raiseArrow x).val.dst = (Z.side true).plug.act x := by
  obtain ⟨_,C,rfl⟩ := Cube.generate x
  rw [raise_flat,dst_eval,constant_vertex]; rfl

theorem flat_src (a : DiscreteArrow Z) : (flatten a).src = a.val.src.src := by
  have h := congrArg (fun t : DiscreteArrow Z => t.val.src.src) (raise_flatten a)
  simpa only [raise_src,Fill.src_act] using h

theorem flat_dst (a : DiscreteArrow Z) : (flatten a).dst = a.val.src.dst := by
  have h := congrArg (fun t : DiscreteArrow Z => t.val.src.dst) (raise_flatten a)
  simpa only [raise_src,Fill.dst_act] using h

theorem flatten_id (Z : Three P) (x : Cell P) :
    flatten ⟨Cell3.id x,Cell3.discrete_id Z x⟩ = (ordinary P Z.shape).fill.act x := by
  have e : (⟨Cell3.id x,Cell3.discrete_id Z x⟩ : DiscreteArrow Z) =
      raiseArrow ((ordinary P Z.shape).fill.act x) := Subtype.ext (raise_old _ _).symm
  rw [e,flatten_raise]

theorem flat_inj {a b : Cell3 Z} {h : a.Discrete} {k : b.Discrete}
    (e : flatten ⟨a,h⟩ = flatten ⟨b,k⟩) : a = b := by
  have t := congrArg raiseArrow e
  rw [raise_flatten,raise_flatten] at t
  exact congrArg Subtype.val t

end WeakUnits.Rewriting
