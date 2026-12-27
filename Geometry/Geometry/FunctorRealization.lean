module
public import Geometry.CategoricalJoin
public import Geometry.ActivePresentations

@[expose] public section

/-! # Homotopy equivalences induced by specific subdivision functors -/

namespace WeakUnits.Geometry.Subdivision
open CategoryTheory Opposite
open scoped Simplicial
open WeakUnits.CutMaps (Thin)
noncomputable section
variable {I J L : Thin} {m n k : ℕ}

variable {A B : Type} [SmallCategory A] [SmallCategory B]

abbrev realizeFunctor (F : A ⥤ B) := (SSet.toTop.map (CategoryTheory.nerveMap F)).hom

def RealizesEquivalence (F : A ⥤ B) : Prop :=
  ∃ e : ContinuousMap.HomotopyEquiv (classifying A) (classifying B),
    e.toFun = realizeFunctor F

def chart (s : IsoCat A (Obj I)) : classifying A ≃ₜ realization I :=
  (classifyingIso s).trans (homeomorphism I).symm

theorem via_chart (s : IsoCat A (Obj I)) (t : IsoCat (Obj J) B) (f : CutMaps.Map I J)
    (h : Pasting.HEquiv (Join.Nerves.induced f)) :
    RealizesEquivalence (s.functor ⋙ functor f ⋙ t.functor) := by
  refine ⟨((chart s).toHomotopyEquiv.trans (induced_equiv h)).trans
    ((homeomorphism J).trans (classifyingIso t)).toHomotopyEquiv,?_⟩
  let g := (nerveOfIso s).hom ≫ (nerveIso I).inv
  let l := (nerveIso J).hom ≫ (nerveOfIso t).hom
  have e : g ≫ arrow (Join.Nerves.map f) ≫ l =
      CategoryTheory.nerveMap (s.functor ⋙ functor f ⋙ t.functor) := by
    dsimp only [g,l]
    rw [Category.assoc,← Category.assoc (arrow _) _,nerve_natural,Category.assoc,
      Iso.inv_hom_id_assoc]
    rfl
  unfold realizeFunctor
  rw [← e]
  simp only [g,l,CategoryTheory.Functor.map_comp]
  rfl

theorem contractible_of_chart (s : IsoCat A (Obj I))
    (h : ContractibleSpace (realization I)) : ContractibleSpace (classifying A) :=
  (chart s).contractibleSpace

theorem via_join (s : IsoCat A (Obj I)) (f : CutMaps.Map I (Join.sum J L))
    (h : Pasting.HEquiv (Join.Nerves.induced f)) :
    RealizesEquivalence (s.functor ⋙ functor f ⋙ toJoin J L) :=
  via_chart s (joinIso J L) f h

end
end WeakUnits.Geometry.Subdivision
