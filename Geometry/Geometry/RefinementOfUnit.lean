module
public import Geometry.PullbackOfFamilies
public import Geometry.SolutionFamily

@[expose] public section

/-! # A strictly natural span with the same local tests as a given unit -/
namespace WeakUnits.Geometry.Sites.Presented
open CategoryTheory Limits
noncomputable section
universe u v
variable {I : Theta.Cat} {J : Type u} [Category.{v} J]
variable {X L M R : J ⥤ Full I}
/-- Pull the common resolution back along the unit. The right leg
has the same status as the unit for every system of local tests. -/
theorem lift_unit (u : X ⟶ L) (p : M ⟶ R) (q : M ⟶ L)
    (a : Projects p) (b : Projects q) :
    ∃ (D : J ⥤ Full I) (l : D ⟶ X) (r : D ⟶ R), Projects l ∧
      ∀ (P : Presented I) (j : J), P.tested (r.app j) ↔ P.tested (u.app j) := by
  refine ⟨pullback u q,pullback.fst u q,pullback.snd u q ≫ p,b.baseChange u,?_⟩
  intro P j
  have := Recognition.three P
  let l := (pullback.fst u q).app j
  let s := (pullback.snd u q).app j
  have hl : P.tested l := P.inverts_pointwise _ ((b.baseChange u).weak j)
  have hp := P.inverts_pointwise _ (a.weak j)
  have hq := P.inverts_pointwise _ (b.weak j)
  have sq : l ≫ u.app j = s ≫ q.app j := NatTrans.congr_app (pullback.condition (f := u) (g := q)) j
  change P.tested (s ≫ p.app j) ↔ _
  constructor
  · intro h
    apply P.tested.of_precomp l _ hl
    rw [sq]
    exact P.tested.comp_mem _ _ (P.tested.of_postcomp s _ hp h) hq
  intro h
  apply P.tested.comp_mem s _ _ hp
  apply P.tested.of_postcomp s _ hq
  rw [← sq]
  exact P.tested.comp_mem _ _ hl h

end
end WeakUnits.Geometry.Sites.Presented
