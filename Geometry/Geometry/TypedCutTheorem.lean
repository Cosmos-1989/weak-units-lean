module
public import Geometry.PortOccurrencePrefix

@[expose] public section

/-! # Exact segmentation of a linear extension at any height, including the empty ends -/

namespace WeakUnits.Geometry.Occurrence.Plane
open Words Cutting Rewriting Rewriting.Connections Rewriting.PortContexts
noncomputable section
variable {P : Rules} {Z : Three P} {C : Computad Z} {x y : C.graph.Obj}

variable (p : C.Two x y)

theorem split_at (r : Extension (planeBook P) p.val)
    {l k : History P} (h : (planar p r).val = l ++ k) :
    ∃! u : Factor p, u.first.val.Presents l ∧ u.last.val.Presents k ∧
      (∀ i, i ∈ closed p u ↔ (r.val i).val < l.length) ∧
      Typed C.graph x y l ∧ Typed C.graph x y k := by
  have g : (model2 P).presents p.val (l ++ k) := h ▸ (planar p r).property
  obtain ⟨a,b,f,e,t⟩ := (planeBook P).top.split g
  let u := recover p ⟨a,b,t⟩
  have w := ((positions p).choose_spec.choose_spec.2 r).1
  change Typed C.graph x y (planar p r).val at w
  rw [h] at w
  refine ⟨u,⟨f,e,support p u r h f e,fun s j => w _ (List.mem_append_left k j),
    fun s j => w _ (List.mem_append_right l j)⟩,?_⟩
  rintro v ⟨_,_,m,_⟩
  apply (closed p).injective
  ext i
  exact (m i).trans (support p u r h f e i).symm

theorem concatenate (u : Factor p) {l k : History P}
    (f : u.first.val.Presents l) (g : u.last.val.Presents k) :
    ∃! r : Extension (planeBook P) p.val,
      (planar p r).val = l ++ k ∧ (∀ i, i ∈ closed p u ↔ (r.val i).val < l.length) := by
  have h := (planeBook P).top.glue (forget p u).seq f g
  obtain ⟨r,e⟩ := (planar p).surjective ⟨l ++ k,h⟩
  have t : (planar p r).val = l ++ k := congrArg Subtype.val e
  exact ⟨r,⟨t,support p u r t f g⟩,fun s hs =>
    (planar p).injective (Subtype.ext (hs.1.trans t.symm))⟩

end
end WeakUnits.Geometry.Occurrence.Plane
