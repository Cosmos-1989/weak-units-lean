module
public import WeakUnits.FlattenNames

@[expose] public section

/-! # The name changes that preserve a flattened arrow -/
namespace WeakUnits.Rewriting
variable {P : Rules} {Z : Three P} {I J : Type}

theorem inv_filter {g : J → I} (inj : Function.Injective g) {f : I → J}
    (inv : ∀ i, g (f i) = i) (p : List I) : p.filterMap (preimage g) = p.map f := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    rw [List.filterMap_cons,(preimage_iff inj).mpr (inv a).symm, List.map_cons]
    exact congrArg (List.cons _) ih

namespace Cube

variable {C : Cube Z I} {T : Cube Z J}

theorem collapse_cut (C : Cube Z I) (s : I → Bool) {g : J → I} (inj : Function.Injective g)
    (surj : Function.Surjective g) :
    ((C.keep g inj).cut (Z.entry C.rule s)).comp (Z.bar (C.rule ∘ g)).onHoles.fill =
      (Z.bar C.rule).onHoles.fill := by
  apply Fill.ext
  intro a
  change (Z.bar (C.rule ∘ g)).onHoles.fill.path
    (((C.keep g inj).cut (Z.entry C.rule s)).insert a) = _
  rcases a with (i|a)
  · obtain ⟨j,rfl⟩ := surj i
    rw [Keep.cut_hit _ _ (b := j) ((preimage_iff inj).mpr rfl),Fill.path_box]
    rfl
  rw [Keep.old,Fill.path_box]
  rfl

theorem face_flat (C : Cube Z I) (s : I → Bool) {g : J → I} (inj : Function.Injective g)
    (surj : Function.Surjective g) : (C.face s g inj).flat = C.flat := by
  change (Z.bar (C.rule ∘ g)).onHoles.fill.act
    (((C.keep g inj).cut (Z.entry C.rule s)).act C.ctx.cell) = _
  rw [← Fill.act_comp,C.collapse_cut s inj surj]; rfl

/-- Once the order of the holes is specified in a fixed representative,
the entire linear context, including its occurrence labels, is forced. -/
theorem recover {U : Cube Z I} {p : Path (slots P (Z.arity C.rule)).rules}
    {q : Path (slots P (Z.arity U.rule)).rules} (a : C.ctx.cell = Cell.ofPath p)
    (b : U.ctx.cell = Cell.ofPath q)
    (e : (Z.bar C.rule).onHoles.path p = (Z.bar U.rule).onHoles.path q)
    (l : holes p.steps = holes q.steps) : C = U := by
  have en : Enumerates (holes p.steps) := Context.linear a
  have h : C.rule = U.rule := by
    apply en.map_ext
    have k := congrArg (fun t => holes t.steps) e
    change holes ((Z.bar C.rule).onHoles.word p.steps) =
      holes ((Z.bar U.rule).onHoles.word q.steps) at k
    rw [Rename.mapped_holes,Rename.mapped_holes,← l] at k
    exact k
  rcases C with ⟨r,c⟩
  rcases U with ⟨z,d⟩
  change r = z at h
  subst z
  have m := (Z.bar r).onHoles_unique (congrArg Path.steps e) l
  have te := congrArg Path.src e
  have de := congrArg Path.dst e
  have t : p = q := Path.ext te de m
  exact congrArg (Cube.mk r) (Context.ext (a.trans ((congrArg Cell.ofPath t).trans b.symm)))

theorem corresponds (e : C.flat = T.flat) :
    ∃ (g : J → I) (inj : Function.Injective g), Function.Surjective g ∧ C.face zero g inj = T := by
  obtain ⟨u,w⟩ := T.flat.rep
  obtain ⟨p,a,b,m,h⟩ := trace (e.trans w)
  obtain ⟨q,c,d,n,k⟩ := trace w
  have l : (holes p.steps).length = (holes q.steps).length := by
    simpa using congrArg List.length (h.trans k.symm)
  obtain ⟨g,f,_,j,fg,gf⟩ := m.matching n l
  have inj := injection_of_inverse fg
  have surj : Function.Surjective g := fun i => ⟨f i,gf i⟩
  refine ⟨g,inj,surj,?_⟩
  let F := (C.keep g inj).cut (Z.entry C.rule zero)
  have y : (C.face zero g inj).ctx.cell = Cell.ofPath (F.path p) :=
    (congrArg F.act a).trans (F.act_mk _)
  apply recover y c
  · rw [d,← b]
    change (Z.bar (C.rule ∘ g)).onHoles.path (F.path p) = _
    rw [← Rename.fill_path,← Fill.path_comp]
    unfold F
    rw [C.collapse_cut zero inj surj,Rename.fill_path]
  · change holes (((C.keep g inj).cut (Z.entry C.rule zero)).expand p.steps) = _
    rw [Keep.output]
    exact (inv_filter inj gf _).trans j

end Cube
end WeakUnits.Rewriting
