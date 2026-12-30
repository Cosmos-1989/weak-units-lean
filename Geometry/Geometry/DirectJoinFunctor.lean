module
public import Geometry.UniversalSubdivisions
public import WeakUnits.DirectJoinComparisons

@[expose] public section

/-! # Factoring the actual collapse functor through the punctured diagram -/
namespace WeakUnits.Geometry.Subdivision
open CategoryTheory Opposite
open scoped Simplicial
open WeakUnits.CutMaps (Thin)
noncomputable section
variable {I J L : Thin} {T : Type} [SmallCategory T]

/-- A strict presentation of the specified functor, including both
summands in its codomain. -/
def JoinForm (F : T ⥤ Joined J L) : Prop :=
  WeakUnits.Join.FiniteOrder L ∧ ∃ D : WeakUnits.Join.Diagram J L,
    ∃ s : IsoCat T (Obj D.total), F = s.functor ⋙ functor D.forget ⋙ toJoin J L

theorem join_form (s : IsoCat T (Obj I)) (f : CutMaps.Map I (WeakUnits.Join.sum J L))
    (h : WeakUnits.Join.Direct f) :
    JoinForm (s.functor ⋙ functor f ⋙ toJoin J L) := by
  obtain ⟨b,D,e,rfl⟩ := h
  exact ⟨b,D,s.trans (iso e),rfl⟩

theorem JoinForm.realizes {F : T ⥤ Joined J L} (h : JoinForm F) :
    RealizesEquivalence F := by
  obtain ⟨b,D,s,rfl⟩ := h
  exact via_join s D.forget ((Pasting.Shape.criterion _).mpr (D.total_test b))

theorem direct_change (e : CutMaps.OrderIso I L) {A B : Thin}
    (f : CutMaps.Map L (WeakUnits.Join.sum A B)) (h : WeakUnits.Join.Direct f) :
    WeakUnits.Join.Direct (CutMaps.thenMap e.forward f) := by
  obtain ⟨b,D,i,rfl⟩ := h
  exact ⟨b,D,e.trans i,rfl⟩

end
end WeakUnits.Geometry.Subdivision
