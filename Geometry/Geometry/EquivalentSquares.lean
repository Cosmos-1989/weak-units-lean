module
public import Geometry.GeneralFactorization

@[expose] public section

/-! # Composition of equivalences along squares of functors -/

namespace WeakUnits.Geometry.SimplicialHo
open CategoryTheory Opposite
open scoped Simplicial
noncomputable section
universe u
variable {X Y Z T : SSet.{u}}

variable {f g h : X ⟶ Y}

theorem Related.refl (f : X ⟶ Y) : Related f f :=
  ⟨Joyal.forgetBit _ ≫ f, rfl, rfl⟩

theorem Related.symm [Y.Quasicategory] (a : Related f g) : Related g f :=
  Same.related ⟨a.same.some.symm⟩

theorem Related.trans [Y.Quasicategory] (a : Related f g) (b : Related g h) :
    Related f h :=
  Same.related ⟨a.same.some ≪≫ b.same.some⟩

/-- Paste two squares whose commutativity is witnessed by natural equivalences. -/
theorem paste {B C : SSet.{u}} {i : X ⟶ Y} {j : Z ⟶ T} {k : B ⟶ C} [C.Quasicategory]
    {p : Y ⟶ T} {q : T ⟶ C} {s : X ⟶ Z} {t : Z ⟶ B}
    (a : Related (i ≫ p) (s ≫ j)) (b : Related (j ≫ q) (t ≫ k)) :
    Related (i ≫ p ≫ q) (s ≫ t ≫ k) := by
  have v := Joyal.related_post a q
  rw [Category.assoc, Category.assoc] at v
  exact v.trans (Joyal.related_pre b s)

end
end WeakUnits.Geometry.SimplicialHo
