module
public import Geometry.StrictSlotProducts
public import Geometry.OccurrenceRegions

@[expose] public section

/-! # From an event of a slot cell to its position inside the composite -/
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
abbrev ambient (b : Obj B) (i : A.J b) := Local K a (U.slots.occ b i)

def positions (b : Obj B) (i : A.J b) : Events K (U.cell b i) ≃o ambient U b i :=
  OrderIso.ofBijective (fun x =>
    ⟨Regions.enter (U.whole b) i trivial x,(U.frame b i).mem x.name⟩)
    ⟨fun _ _ e => (Regions.enter (U.whole b) i trivial).injective
      (congrArg (fun t : ambient U b i => t.val) e),by
      intro y
      obtain ⟨x,e⟩ := ((U.frame b i).range y.val.name).mp y.property
      exact ⟨⟨x⟩,Subtype.ext ((names _ _).injective e)⟩⟩
    (fun _ _ => (Regions.enter (U.whole b) i trivial).le_iff_le)

variable {b c d : Obj B}

def finer (f : b ⟶ c) (i : A.J c) :
    Events K (U.cell c i) ↪o Events K (U.cell b (A.parent (leOfHom f) i)) :=
  Regions.enter (U.piece (leOfHom f) _) i (A.covers _ i)

theorem commutes (f : b ⟶ c) (i : A.J c) (x : Events K (U.cell c i)) :
    positions U b _ (finer U f i x) =
      inclusion (K := K) (a := a) (U.slots.incl (leOfHom f) i) (positions U c i x) :=
  Subtype.ext ((names _ _).injective (U.coherent _ _ i (A.covers (leOfHom f) i) x.name).symm)

theorem inclusion_name (f : b ⟶ c) (i : A.J c) (x : Events K (U.cell c i)) :
    (finer U f i x).name =
      (U.piece (leOfHom f) _).name i (A.covers (leOfHom f) i) x.name := rfl

end
end WeakUnits.Geometry.Subdivision.SlotCuts
