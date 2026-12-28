module
public import Geometry.GeometricPasting
public import Geometry.ThetaDiagrams

@[expose] public section

/-! # The pushout property for simplicial presheaves in Mathlib -/

namespace WeakUnits.Geometry.Sites
open CategoryTheory Opposite Limits
open scoped Simplicial
noncomputable section
open Theta Theta.Site
variable {C : Theta.Cat} {F G H K L : Full C} {X Y Z R : Pre C}
variable {a : F ⟶ G} {b : F ⟶ H} {c : G ⟶ K} {d : H ⟶ K}

theorem read_maps (t : Transform (read F) (read G)) :
    readMap (maps F G t) = t := (maps F G).symm_apply_apply t

theorem write_comp (u : Transform (read F) (read G)) (v : Transform (read G) (read H)) :
    maps F H (u.thenMap v) = maps F G u ≫ maps G H v := by
  apply read_injective
  rw [read_maps,read_comp,read_maps,read_maps]

theorem pushout_of_read
    (w : SmallObject.Pushout (readMap a) (readMap b) (readMap c) (readMap d)) :
    IsPushout a b c d := by
  apply IsPushout.mk'
  · exact read_injective w.comm
  · intro T u v e f
    exact read_injective (w.unique (congrArg readMap e) (congrArg readMap f))
  intro T u v e
  obtain ⟨l,r,s⟩ := w.glue (readMap u) (readMap v) (congrArg readMap e)
  refine ⟨maps K T l,read_injective ?_,read_injective ?_⟩
  · rw [read_comp,read_maps,r]
  rw [read_comp,read_maps,s]

theorem written_glue (w : IsPushout a b c d)
    (u : Transform (read G) (read L)) (v : Transform (read H) (read L))
    (e : (readMap a).thenMap u = (readMap b).thenMap v) :
    ∃ t : Transform (read K) (read L), (readMap c).thenMap t = u ∧ (readMap d).thenMap t = v := by
  let r := maps G L u
  let s := maps H L v
  have t : a ≫ r = b ≫ s := by
    apply read_injective
    unfold r s
    rw [read_comp,read_comp,read_maps,read_maps]
    exact e
  refine ⟨readMap (w.desc r s t),?_,?_⟩
  · exact (congrArg readMap (w.inl_desc r s t)).trans (read_maps u)
  exact (congrArg readMap (w.inr_desc r s t)).trans (read_maps v)

theorem written_unique (w : IsPushout a b c d)
    {u v : Transform (read K) (read L)}
    (e : (readMap c).thenMap u = (readMap c).thenMap v)
    (f : (readMap d).thenMap u = (readMap d).thenMap v) : u = v := by
  apply (maps K L).injective
  apply w.hom_ext
  · apply read_injective
    rw [read_comp,read_comp,read_maps,read_maps]
    exact e
  apply read_injective
  rw [read_comp,read_comp,read_maps,read_maps]
  exact f

theorem read_pushout (w : IsPushout a b c d) :
    SmallObject.Pushout (readMap a) (readMap b) (readMap c) (readMap d) := by
  refine ⟨congrArg readMap w.w, ?_, ?_⟩
  · intro R
    exact written_glue (L := simplicial R) w
  intro R
  exact @written_unique C F G H K (simplicial R) a b c d w

theorem pushout_iff :
    IsPushout a b c d ↔
      SmallObject.Pushout (readMap a) (readMap b) (readMap c) (readMap d) :=
  ⟨read_pushout,pushout_of_read⟩

end
end WeakUnits.Geometry.Sites
