module
public import WeakUnits.SlotReflection

@[expose] public section

/-! # Simultaneous contexts in a lower product -/
namespace WeakUnits.Rewriting
open Cube
variable {P : Rules} {Z : Three P} {I J K : Type} {A : Signature P.Edge} {d : Axis}

def sumList (p : List I) (q : List J) : List (I ⊕ J) := p.map Sum.inl ++ q.map Sum.inr

theorem Enumerates.sum {p : List I} {q : List J} (m : Enumerates p)
    (n : Enumerates q) : Enumerates (sumList p q) := by
  constructor
  · apply List.nodup_append.mpr
    refine ⟨List.pairwise_map.mpr (m.1.imp fun h e => h (Sum.inl.inj e)),
      List.pairwise_map.mpr (n.1.imp fun h e => h (Sum.inr.inj e)),?_⟩
    intro x a y b
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp a
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp b
    exact nofun
  rintro (i|j)
  · exact List.mem_append_left _ (List.mem_map.mpr ⟨_,m.2 i,rfl⟩)
  · exact List.mem_append_right _ (List.mem_map.mpr ⟨_,n.2 j,rfl⟩)

theorem Axis.fits_iff (d : Axis) (x y : Cell P) :
    d.Fits x y ↔ (d = .vertical → x.dst = y.src) := by cases d <;> simp [Fits]

theorem Axis.linear {x y : Cell (slots P A).rules} {p q : List A.Box}
    (h : d.Fits x y)
    (l : ∃ u, x = Cell.ofPath u ∧ holes u.steps = p)
    (r : ∃ v, y = Cell.ofPath v ∧ holes v.steps = q)
    (k : Enumerates (p ++ q)) :
    ∃ u, d.prod x y = Cell.ofPath u ∧ Linear u.steps := by
  obtain ⟨a,rfl,rfl⟩ := l
  obtain ⟨b,rfl,rfl⟩ := r
  refine ⟨_,d.prod_mk a b h,?_⟩
  unfold Linear
  rw [Axis.holes_path]
  exact k

namespace Cube

variable (C : Cube Z I) (T : Cube Z J)

def relabel {s : K → Z.shape.Box} (g : I → K) (e : ∀ i, s (g i) = C.rule i) :
    Rename (Z.arity C.rule) (Z.arity s) where
  box := g
  src i := congrArg Z.shape.input (e i)
  dst i := congrArg Z.shape.output (e i)

abbrev unionRule := Sum.elim C.rule T.rule

abbrev leftName : Rename (Z.arity C.rule) (Z.arity (C.unionRule T)) :=
  C.relabel Sum.inl (fun _ => rfl)
abbrev rightName : Rename (Z.arity T.rule) (Z.arity (C.unionRule T)) :=
  T.relabel Sum.inr (fun _ => rfl)

noncomputable def lCell := (C.leftName T).onHoles.fill.act C.ctx.cell
noncomputable def rCell := (C.rightName T).onHoles.fill.act T.ctx.cell

def Linked (d : Axis) := d.Fits C.flat T.flat

variable {C T}

theorem Linked.vtx (h : C.Linked T d) (s : I → Bool) (t : J → Bool) :
    d.Fits (C.vertex s) (T.vertex t) := by
  simpa only [Linked,Axis.fits_iff,src_flat,dst_flat,src_vertex,dst_vertex] using h

theorem linked_of_vtx {s : I → Bool} {t : J → Bool}
    (h : d.Fits (C.vertex s) (T.vertex t)) : C.Linked T d := by
  simpa only [Linked,Axis.fits_iff,src_flat,dst_flat,src_vertex,dst_vertex] using h

theorem Linked.composable (h : C.Linked T d) : d.Fits (C.lCell T) (C.rCell T) := by
  simpa only [Linked,lCell,rCell,flat,Axis.fits_iff,Fill.src_act,Fill.dst_act] using h

theorem Linked.linear (h : C.Linked T d) :
    ∃ u, d.prod (C.lCell T) (C.rCell T) = Cell.ofPath u ∧ Linear u.steps := by
  obtain ⟨a,x,k⟩ := C.ctx.valid
  obtain ⟨b,y,l⟩ := T.ctx.valid
  refine Axis.linear h.composable ?_ ?_ (Enumerates.sum (p := holes a.steps) (q := holes b.steps) k l)
  · rw [lCell,x,Fill.act_mk,Rename.fill_path]
    exact ⟨_,rfl,(C.leftName T).mapped_holes _⟩
  rw [rCell,y,Fill.act_mk,Rename.fill_path]
  exact ⟨_,rfl,(C.rightName T).mapped_holes _⟩

noncomputable def join (C : Cube Z I) (T : Cube Z J) (h : C.Linked T d) : Cube Z (I ⊕ J) :=
  ⟨C.unionRule T,⟨_,h.linear⟩⟩

theorem Linked.left (h : C.Linked T d) (t : J → Bool) : d.L.Ok C (T.vertex t) :=
  (d.L.ok_iff _ _ zero).mpr (h.vtx _ t)

theorem Linked.right (h : C.Linked T d) (s : I → Bool) : d.R.Ok T (C.vertex s) :=
  (d.R.ok_iff _ _ zero).mpr (h.vtx s _)

theorem Linked.flat_join (h : C.Linked T d) :
    (C.join T h).flat = d.prod C.flat T.flat := by
  let F := (Z.bar (C.unionRule T)).onHoles.fill
  have a : (C.leftName T).onHoles.fill.comp F = (Z.bar C.rule).onHoles.fill := by
    apply Fill.ext
    rintro (i|b) <;> exact F.path_box _
  have b : (C.rightName T).onHoles.fill.comp F = (Z.bar T.rule).onHoles.fill := by
    apply Fill.ext
    rintro (i|b) <;> exact F.path_box _
  change F.act (d.prod (C.lCell T) (C.rCell T)) = _
  rw [Axis.act_prod F h.composable,lCell,rCell,← Fill.act_comp,← Fill.act_comp,a,b]
  rfl

theorem Linked.vertex_join (h : C.Linked T d) (s : I ⊕ J → Bool) :
    (C.join T h).vertex s = d.prod (C.vertex (s ∘ Sum.inl)) (T.vertex (s ∘ Sum.inr)) := by
  let F := (Z.entry (C.unionRule T) s).plug
  have a : (C.leftName T).onHoles.fill.comp F = (Z.entry C.rule (s ∘ Sum.inl)).plug := by
    apply Fill.ext
    rintro (i|b) <;> exact F.path_box _
  have b : (C.rightName T).onHoles.fill.comp F = (Z.entry T.rule (s ∘ Sum.inr)).plug := by
    apply Fill.ext
    rintro (i|b) <;> exact F.path_box _
  change F.act (d.prod (C.lCell T) (C.rCell T)) = _
  rw [Axis.act_prod F h.composable,lCell,rCell,← Fill.act_comp,← Fill.act_comp,a,b]
  rfl

end Cube
end WeakUnits.Rewriting
