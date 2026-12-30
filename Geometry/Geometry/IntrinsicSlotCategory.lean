module
public import Geometry.LocalCutProducts

@[expose] public section

/-! # Lifting a prescribed base arrow exactly when every restricted cut occurs -/
namespace WeakUnits.Geometry.Subdivision.SlotCuts
open CategoryTheory
open WeakUnits.CutMaps (Thin)
open WeakUnits.Geometry.Occurrence
open WeakUnits.Join (Levels Across Slots)
open Words Cutting Orders
noncomputable section
variable {G C : Type} {M : Model G C} {K : Book M} {a : C}
    {P Q H : K.E a → Prop}
variable {B : Thin} {A : Allocation B} (U : Cutting.Assembly K a A)
variable {D T : Type} [SmallCategory D] [SmallCategory T] (v : D ⥤ Obj B)

abbrev LocalCharts := Grothendieck (v ⋙ internalDiagram U)

def chartIso (e : IsoCat T (Grothendieck (v ⋙ externalDiagram U))) :
    IsoCat T (LocalCharts U v) :=
  e.trans (liftIso (CategoryTheory.Functor.isoWhiskerLeft v (coordinateIso U)))

theorem same_base (e : IsoCat T (Grothendieck (v ⋙ externalDiagram U))) :
    (chartIso U v e).functor ⋙ Grothendieck.forget (v ⋙ internalDiagram U) =
      e.functor ⋙ Grothendieck.forget (v ⋙ externalDiagram U) := rfl

def Keeps {p q : LocalCharts U v} (d : p.base ⟶ q.base) : Prop :=
  ∀ i : A.J (v.obj q.base), Set.Ioo ⊥ ⊤ ∩ pre (finer U (v.map d) i) ''
    (p.fiber (A.parent (leOfHom (v.map d)) i)).val ⊆ (q.fiber i).val

theorem keeps_iff {p q : LocalCharts U v} (d : p.base ⟶ q.base) :
    Keeps U v (p := p) (q := q) d ↔
      ∃ f : p ⟶ q, f.base = d := by
  constructor
  · intro h
    refine ⟨⟨d,fun i => homOfLE ?_⟩,rfl⟩
    change (((internalDiagram U).map (v.map d)).toFunctor.obj p.fiber i).val ⊆ (q.fiber i).val
    exact Set.Subset.trans (cell_map U (v.map d) p.fiber i).le (h i)
  · rintro ⟨f,rfl⟩ i
    exact Set.Subset.trans (cell_map U (v.map f.base) p.fiber i).ge (leOfHom (f.fiber i))

theorem lift_iff (e : IsoCat T (LocalCharts U v)) {p q : T}
    (d : (e.functor.obj p).base ⟶ (e.functor.obj q).base) :
    (∃ f : p ⟶ q, (e.functor.map f).base = d) ↔
      Keeps U v (p := e.functor.obj p) (q := e.functor.obj q) d := by
  rw [keeps_iff]
  refine ⟨fun ⟨f,h⟩ => ⟨e.functor.map f,h⟩,?_⟩
  rintro ⟨g,rfl⟩
  exact ⟨e.functor.preimage g, by rw [e.functor.map_preimage]⟩

end
end WeakUnits.Geometry.Subdivision.SlotCuts
