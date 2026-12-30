module
public import Geometry.FreeTowerJoin
public import Geometry.StrictChartPartitions

@[expose] public section

/-! # Passage to the original base category while preserving both summands -/
namespace WeakUnits.Geometry.Subdivision
open CategoryTheory Opposite
open scoped Simplicial
open WeakUnits.CutMaps (Thin)
noncomputable section
variable {I J L : Thin} {T : Type} [SmallCategory T]

variable {M A B : Type} [SmallCategory M] [SmallCategory A] [SmallCategory B]

/-- Change the right summand to an isomorphic category. The comparison
on the left remains literally the identity on objects. -/
def PresentedJoin (F : T ⥤ CategoryTheory.Join (Obj J) B) : Prop :=
  ∃ (L : Thin) (r : IsoCat (Obj L) B) (q : IsoCat (Joined J L)
      (CategoryTheory.Join (Obj J) B)) (G : T ⥤ Joined J L),
    (∀ a, q.functor.obj (.left a) = .left a) ∧
    (∀ b, q.functor.obj (.right b) = .right (r.functor.obj b)) ∧
    JoinForm G ∧ F = G ⋙ q.functor

theorem PresentedJoin.realizes {F : T ⥤ CategoryTheory.Join (Obj J) B}
    (h : PresentedJoin F) : RealizesEquivalence F := by
  obtain ⟨_,_,q,_,_,_,e,rfl⟩ := h
  exact e.realizes.target q

theorem present_join (s : IsoCat T M) {F : M ⥤ Joined J L} (h : JoinForm F)
    (l : IsoCat (Obj L) A) (r : IsoCat A B) :
    PresentedJoin ((s.functor ⋙ F ⋙ (joinOfIso (IsoCat.refl (Obj J)) l).functor) ⋙
      (joinOfIso (IsoCat.refl (Obj J)) r).functor) := by
  let p := IsoCat.refl (Obj J)
  refine ⟨L,l.trans r,(joinOfIso p l).trans (joinOfIso p r),s.functor ⋙ F,
    fun _ => rfl,fun _ => rfl,?_,rfl⟩
  obtain ⟨b,D,e,rfl⟩ := h
  exact ⟨b,D,s.trans e,rfl⟩

end
end WeakUnits.Geometry.Subdivision
