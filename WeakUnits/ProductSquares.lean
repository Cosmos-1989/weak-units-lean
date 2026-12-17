module
public import WeakUnits.JoinedCube

@[expose] public section

/-! # Each pair of actions in different slots gives a square -/
namespace WeakUnits.Rewriting
variable {P : Rules} {Z : Three P} {I J : Type} {d : Axis}

theorem preimage_none {g : J → I} (inj : Function.Injective g) {i : I} (n : ∀ j, i ≠ g j) :
    preimage g i = none := by
  cases k : preimage g i with
  | none => rfl
  | some j => exact False.elim (n j ((preimage_iff inj).mp k))

theorem inl_inj : Function.Injective (Sum.inl : I → I ⊕ J) := fun _ _ => Sum.inl.inj
theorem inr_inj : Function.Injective (Sum.inr : J → I ⊕ J) := fun _ _ => Sum.inr.inj

namespace Cube
variable {C : Cube Z I} {T : Cube Z J}

theorem Linked.left_face (h : C.Linked T d) (s : I ⊕ J → Bool) :
    (C.join T h).face s Sum.inl inl_inj =
      d.L.mount (T.vertex (s ∘ Sum.inr)) C := by
  let M := C.join T h
  let K := M.keep Sum.inl inl_inj
  let F := Z.entry (C.unionRule T) s
  let H : Fill (slots P (Z.arity (C.unionRule T))) (slots P (Z.arity C.rule)) := K.cut F
  have a : (C.leftName T).onHoles.fill.comp H = Fill.unit (slots P (Z.arity C.rule)) := by
    apply Fill.ext
    rintro (i|b)
    · exact (H.path_box _).trans (K.cut_hit F ((preimage_iff inl_inj).mpr rfl))
    · exact (H.path_box _).trans (K.old F b)
  have b : (C.rightName T).onHoles.fill.comp H =
      (Z.entry T.rule (s ∘ Sum.inr)).plug.comp (ordinary P (Z.arity C.rule)).fill := by
    apply Fill.ext
    rintro (j|b)
    · have no : K.key (.inr j) = none :=
        preimage_none inl_inj (by intro i; exact nofun)
      exact (H.path_box _).trans ((K.cut_miss F no).trans (Rename.fill_path _ _).symm)
    · exact (H.path_box _).trans ((K.old F b).trans ((ordinary P (Z.arity C.rule)).fill.path_box b).symm)
  apply congrArg (Cube.mk C.rule)
  apply Context.ext
  change H.act (d.prod (C.lCell T) (C.rCell T)) = _
  rw [Axis.act_prod H h.composable,lCell,rCell,← Fill.act_comp,← Fill.act_comp,a,b,
    Fill.act_unit,Fill.act_comp]
  exact (h.left (s ∘ Sum.inr)).cell.symm

theorem Linked.left_edge (h : C.Linked T d) (s : I ⊕ J → Bool) (i : I) :
    (C.join T h).edge s (.inl i) =
      d.L.mount (T.vertex (s ∘ Sum.inr)) (C.edge (s ∘ Sum.inl) i) := by
  rw [← edge_face _ s Sum.inl inl_inj i,h.left_face,(h.left _).mounted_edge]

theorem Linked.right_face (h : C.Linked T d) (s : I ⊕ J → Bool) :
    (C.join T h).face s Sum.inr inr_inj =
      d.R.mount (C.vertex (s ∘ Sum.inl)) T := by
  let M := C.join T h
  let K := M.keep Sum.inr inr_inj
  let F := Z.entry (C.unionRule T) s
  let H : Fill (slots P (Z.arity (C.unionRule T))) (slots P (Z.arity T.rule)) := K.cut F
  have a : (C.rightName T).onHoles.fill.comp H = Fill.unit (slots P (Z.arity T.rule)) := by
    apply Fill.ext
    rintro (i|b)
    · exact (H.path_box _).trans (K.cut_hit F ((preimage_iff inr_inj).mpr rfl))
    · exact (H.path_box _).trans (K.old F b)
  have b : (C.leftName T).onHoles.fill.comp H =
      (Z.entry C.rule (s ∘ Sum.inl)).plug.comp (ordinary P (Z.arity T.rule)).fill := by
    apply Fill.ext
    rintro (j|b)
    · have no : K.key (.inl j) = none :=
        preimage_none inr_inj (by intro i; exact nofun)
      exact (H.path_box _).trans ((K.cut_miss F no).trans (Rename.fill_path _ _).symm)
    · exact (H.path_box _).trans ((K.old F b).trans ((ordinary P (Z.arity T.rule)).fill.path_box b).symm)
  apply congrArg (Cube.mk T.rule)
  apply Context.ext
  change H.act (d.prod (C.lCell T) (C.rCell T)) = _
  rw [Axis.act_prod H h.composable,lCell,rCell,← Fill.act_comp,← Fill.act_comp,a,b,
    Fill.act_unit,Fill.act_comp]
  exact (h.right (s ∘ Sum.inl)).cell.symm

theorem Linked.right_edge (h : C.Linked T d) (s : I ⊕ J → Bool) (i : J) :
    (C.join T h).edge s (.inr i) =
      d.R.mount (C.vertex (s ∘ Sum.inl)) (T.edge (s ∘ Sum.inr) i) := by
  rw [← edge_face _ s Sum.inr inr_inj i,h.right_face,(h.right _).mounted_edge]

theorem face_identity (C : Cube Z I) (s : I → Bool) :
    C.face s id (fun _ _ h => h) = C := by
  let K := C.keep id (fun _ _ h => h)
  have a : K.cut (Z.entry C.rule s) = Fill.unit (slots P (Z.arity C.rule)) := by
    apply Fill.ext
    rintro (i|b)
    · exact K.cut_hit _ ((preimage_iff (show Function.Injective (@id I) from fun _ _ h => h)).mpr rfl)
    · exact K.old _ _
  apply congrArg (Cube.mk C.rule)
  apply Context.ext
  change (K.cut _).act C.ctx.cell = C.ctx.cell
  rw [a,Fill.act_unit]

@[simp] theorem action_edge (a : Action Z) (s : Unit → Bool) (i : Unit) :
    a.edge s i = a := a.face_identity s

end Cube

open Cube

theorem Axis.cross {a b : Action Z} (h : d.Fits (a.atSide false) (b.atSide false)) :
    Swap (d.L.mount (b.atSide false) a) (d.R.mount (a.atSide true) b)
      (d.R.mount (a.atSide false) b) (d.L.mount (b.atSide true) a) := by
  have k : a.Linked b d := linked_of_vtx (s := zero) (t := zero) h
  have ne : (Sum.inl () : Unit ⊕ Unit) ≠ Sum.inr () := nofun
  have t := (a.join b k).swap_edges (s := zero) ne rfl rfl
  rw [k.left_edge,k.right_edge,k.left_edge,k.right_edge,
    action_edge,action_edge,action_edge,action_edge] at t
  exact t

end WeakUnits.Rewriting
