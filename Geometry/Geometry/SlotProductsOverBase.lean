module
public import Geometry.SlotCutDiagram

@[expose] public section

/-! # A change of fibre coordinates over the identical category of base presentations -/
namespace WeakUnits.Geometry.Subdivision.SlotCuts
open CategoryTheory
open WeakUnits.CutMaps (Thin)
open WeakUnits.Geometry.Occurrence
open WeakUnits.Join (Levels Across Slots)
open Words Cutting Orders
noncomputable section
variable {G C : Type} {M : Model G C} {K : Book M} {a : C}
    {P Q H : K.E a → Prop}
variable {B : Thin} (S : Slots (K.E a) B)
variable {D T : Type} [SmallCategory D] [SmallCategory T] (v : D ⥤ Obj B)

def over : IsoCat (Grothendieck (v ⋙ flagFamily S (K.R a)))
    (Grothendieck (v ⋙ products S)) :=
  liftIso (CategoryTheory.Functor.isoWhiskerLeft v (natural S))

theorem over_projection :
    (over S v).functor ⋙ Grothendieck.forget (v ⋙ products S) =
      Grothendieck.forget (v ⋙ flagFamily S (K.R a)) := rfl

def identify (e : IsoCat T (Grothendieck (v ⋙ flagFamily S (K.R a)))) :
    IsoCat T (Grothendieck (v ⋙ products S)) :=
  e.trans (over S v)

theorem identify_projection (e : IsoCat T (Grothendieck (v ⋙ flagFamily S (K.R a)))) :
    (identify S v e).functor ⋙ Grothendieck.forget (v ⋙ products S) =
      e.functor ⋙ Grothendieck.forget (v ⋙ flagFamily S (K.R a)) := rfl

theorem identify_cuts (e : IsoCat T (Grothendieck (v ⋙ flagFamily S (K.R a)))) (t : T)
    (i : S.J (v.obj (e.functor.obj t).base)) :
    ((identify S v e).functor.obj t).fiber i = extract ((e.functor.obj t).fiber i) := rfl

end
end WeakUnits.Geometry.Subdivision.SlotCuts
