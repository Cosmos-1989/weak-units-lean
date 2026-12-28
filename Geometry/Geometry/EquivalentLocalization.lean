module
public import Geometry.CategoricalCancellation
public import Geometry.EssentialImage

@[expose] public section

/-! # Natural equivalences of localization functors -/

namespace WeakUnits.Geometry.Joyal
open CategoryTheory Opposite SSet Limits
open scoped Simplicial
noncomputable section
universe u
variable {X Y Z T : SSet.{u}} {m n : ℕ} {p : X ⟶ Y} {x y : X _⦋0⦌}
open SSet.HomotopyCategory (homMk)
open MonoidalCategory MonoidalClosed
open SimplicialHo (diagrams Categorical Related)
variable {W : X _⦋1⦌ → Prop} {i j : X ⟶ Y}

theorem equivalent_categorical (h : Related i j) : Categorical i ↔ Categorical j := by
  have t (T : SSet.{u}) :
      (mapHomotopyCategory ((pre i).app T)).IsEquivalence ↔
        (mapHomotopyCategory ((pre j).app T)).IsEquivalence :=
    Functor.isEquivalence_iff_of_iso (h.before T).iso.some
  exact ⟨fun a T k => (t T).mp (a T k), fun b T k => (t T).mpr (b T k)⟩

namespace Marked

theorem equivalent_restriction (h : Related i j) (a : Inverts W i) (b : Inverts W j)
    (T : SSet.{u}) : Related (restrict a T) (restrict b T) := by
  apply Image.full_related (P := selected W T)
  change Related (restrict a T ≫ inclusion W T) (restrict b T ≫ inclusion W T)
  rw [restrict_inclusion, restrict_inclusion]
  exact h.before T

theorem IsLocalization.related (a : IsLocalization W i) (h : Related i j) :
    IsLocalization W j where
  target := a.target
  arrows := a.arrows.related h
  universal T _ := (equivalent_categorical
    (equivalent_restriction h a.arrows (a.arrows.related h) T)).mp (a.universal T)

theorem equivalent_localization [Y.Quasicategory] (h : Related i j) :
    IsLocalization W i ↔ IsLocalization W j :=
  ⟨fun a => a.related h, fun b => b.related
    (SimplicialHo.same_iff.mp ⟨(SimplicialHo.same_iff.mpr h).some.symm⟩)⟩

/-- The localization property detects a categorical equivalence in a triangle
that commutes through a specified natural equivalence. -/
theorem IsLocalization.triangle (a : IsLocalization W i) [Z.Quasicategory]
    {q : Y ⟶ Z} {f : X ⟶ Z} (h : Related (i ≫ q) f) :
    Categorical q ↔ IsLocalization W f :=
  (a.post_iff q).symm.trans (equivalent_localization h)

end Marked

end
end WeakUnits.Geometry.Joyal
