module
public import Geometry.FullImage
public import Geometry.EquivalentSquares

@[expose] public section

/-! # Restricting a categorical equivalence to full subquasicategories -/

namespace WeakUnits.Geometry.Joyal.Image
open CategoryTheory Opposite SSet Limits
open scoped Simplicial
noncomputable section
universe u

open MonoidalCategory MonoidalClosed
open SimplicialHo (diagrams)
variable {X Y Z K L : SSet.{u}} {P : X _⦋0⦌ → Prop}

open SimplicialHo (Categorical Related Pair)
variable {V : SSet.{u}} {Q : Y _⦋0⦌ → Prop}

def ClosedUnderIso (P : X _⦋0⦌ → Prop) : Prop :=
  ∀ {x y}, Linked (X := X) x y → (P x ↔ P y)

theorem range_closed (i : Z ⟶ X) : ClosedUnderIso (Range i) := by
  intro x y h
  constructor
  · rintro ⟨z,k⟩
    exact ⟨z,k.trans h⟩
  rintro ⟨z,k⟩
  exact ⟨z,k.trans h.symm⟩

def restrictTo (s : X ⟶ Y) (h : ∀ x, P x → Q (s.app _ x)) :
    (full P : SSet) ⟶ (full Q : SSet) :=
  fullLift (P := Q) ((full P).ι ≫ s) (fun x => h _ (full_at x))

theorem restrictTo_incl (s : X ⟶ Y) (h : ∀ x, P x → Q (s.app _ x)) :
    restrictTo s h ≫ (full Q).ι = (full P).ι ≫ s := rfl

theorem restricted_unit {s : X ⟶ Y} {t : Y ⟶ X}
    (h : ∀ x, P x → Q (s.app _ x)) (k : ∀ y, Q y → P (t.app _ y))
    (e : Related (𝟙 X) (s ≫ t)) :
    Related (𝟙 (full P : SSet)) (restrictTo s h ≫ restrictTo t k) := by
  apply full_related
  rw [Category.id_comp,Category.assoc,restrictTo_incl,← Category.assoc,
    restrictTo_incl,Category.assoc]
  simpa only [Category.comp_id] using related_pre e (full P).ι

theorem restricted_equivalence [X.Quasicategory] [Y.Quasicategory] {s : X ⟶ Y}
    (e : Categorical s) (h : ∀ x, P x ↔ Q (s.app _ x)) (d : ClosedUnderIso Q) :
    Categorical (restrictTo (P := P) (Q := Q) s (fun x => (h x).mp)) := by
  obtain ⟨t,k⟩ := SimplicialHo.categorical_iff.mp e
  have v : ∀ y, Q y → P (t.app _ y) :=
    fun y u => (h _).mpr ((d (link k.counit y)).mp u)
  exact SimplicialHo.Inverses.categorical
    ⟨restricted_unit _ v k.unit,restricted_unit v _ k.counit⟩

end
end WeakUnits.Geometry.Joyal.Image
