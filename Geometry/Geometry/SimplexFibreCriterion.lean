module
public import Geometry.InitialSimplexVertex

@[expose] public section

/-! # Detection of acyclic Kan fibrations over arbitrary bases by vertex fibres -/
namespace WeakUnits.Geometry.KanQuillen
open CategoryTheory Limits Opposite HomotopicalAlgebra
open scoped Simplicial
noncomputable section
local instance modelForSimplexFibreCriterion : ModelCategory SSet.{0} := model
namespace Fibres
variable {A B C D E F X Y : SSet.{0}} {n m : ℕ}

def AtPoints (p : E ⟶ B) : Prop := ∀ {T : SSet.{0}} (x : Δ[0] ⟶ B)
    (i : T ⟶ E) (f : T ⟶ Δ[0]), IsPullback i f p x → WeakEquivalence f

theorem simplex {p : E ⟶ B} (k : Fibration p) (h : AtPoints p)
    {j : Δ[n] ⟶ B} {i : D ⟶ E} {f : D ⟶ Δ[n]} (w : IsPullback i f p j) :
    WeakEquivalence f := by
  let u := pullback.fst f (first n)
  let v := pullback.snd f (first n)
  have s : IsPullback u v f (first n) := IsPullback.of_hasPullback _ _
  have wv := h _ _ _ (s.paste_horiz w)
  have wz := weak_first n
  have wu := right_proper s.flip wz (FibrantBaseChange.along i w k)
  exact weakEquivalence_of_precomp_of_fac s.w

theorem test {p : E ⟶ B} (k : Fibration p) : WeakEquivalence p ↔ AtPoints p := by
  refine ⟨fun e _ _ _ f w => FibrantBaseChange.trivial f w.flip k e,fun h => ?_⟩
  suffices l : SSet.modelCategoryQuillen.I.rlp p from ((acyclic_fibration _).mpr l).2
  rintro _ _ _ ⟨n⟩
  constructor
  intro a b sq
  let i := pullback.fst p b
  let f := pullback.snd p b
  have w : IsPullback i f p b := IsPullback.of_hasPullback _ _
  have l : HasLiftingProperty (∂Δ[n]).ι f :=
    (acyclic_fibration _).mp ⟨FibrantBaseChange.along i w k,simplex k h w⟩ _ ⟨n⟩
  have s : CommSq (w.lift a (∂Δ[n]).ι sq.w) (∂Δ[n]).ι f (𝟙 Δ[n]) :=
    ⟨(w.lift_snd _ _ _).trans (Category.comp_id _).symm⟩
  refine ⟨⟨s.lift ≫ i,?_,?_⟩⟩
  · rw [← Category.assoc,s.fac_left,w.lift_fst]
  rw [Category.assoc,w.w,← Category.assoc,s.fac_right,Category.id_comp]

end Fibres
end
end WeakUnits.Geometry.KanQuillen
