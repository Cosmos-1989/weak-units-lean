module
public import Geometry.ExchangeDiagrams

@[expose] public section

/-! # The full functor quasicategory on diagrams inverting a class of edges -/

namespace WeakUnits.Geometry.Joyal
open CategoryTheory Opposite SSet MonoidalCategory MonoidalClosed
open scoped Simplicial
noncomputable section
universe u
open SimplicialHo (Related Inverses Categorical Pair diagrams pointIn)
variable {K L X Y Z T : SSet.{u}}

namespace Marked
variable {W : X _⦋1⦌ → Prop} {i : X ⟶ Y}

def Inverts (W : X _⦋1⦌ → Prop) (f : X ⟶ T) :=
  ∀ e, W e → IsoEdge (X := T) (f.app _ e)

theorem Inverts.post {f : X ⟶ T} (h : Inverts W f) (g : T ⟶ Y) : Inverts W (f ≫ g) :=
  fun e u => (h e u).map g

theorem Inverts.related {f g : X ⟶ T} (h : Inverts W f) (k : Related f g) :
    Inverts W g := fun e a => (related_iff_isoEdge k e).mp (h e a)

def selected (W : X _⦋1⦌ → Prop) (T : SSet.{u}) (z : (diagrams X T) _⦋0⦌) :=
  Inverts W ((vertices X T).symm z)

abbrev inverting (W : X _⦋1⦌ → Prop) (T : SSet.{u}) : SSet.{u} := full (selected W T)
abbrev inclusion (W : X _⦋1⦌ → Prop) (T : SSet.{u}) :
    inverting W T ⟶ diagrams X T := (full (selected W T)).ι

theorem quasi (W : X _⦋1⦌ → Prop) (T : SSet.{u}) [T.Quasicategory] :
    (inverting W T).Quasicategory := full_quasi _

theorem vertex (W : X _⦋1⦌ → Prop) (f : X ⟶ T) :
    selected W T (vertices X T f) ↔ Inverts W f := by
  rw [selected,Equiv.symm_apply_apply]

theorem at_each [T.Quasicategory] (f : K ⟶ diagrams X T) :
    Inverts W (exchangeDiagrams f) ↔ ∀ k, selected W T (f.app _ k) := by
  constructor
  · intro h k
    have d := h.post (evaluate T k)
    rw [exchange_evaluate] at d
    exact d
  intro h e w
  apply (pointwise _).mpr
  intro k
  have t : Inverts W (exchangeDiagrams f ≫ evaluate T k) := by
    rw [exchange_evaluate]
    exact h k
  exact t e w

theorem restriction_lands (h : Inverts W i) (T : SSet.{u}) :
    ∀ y, selected W T (((pre i).app T).app _ y) := by
  intro y
  obtain ⟨g,rfl⟩ := (vertices _ _).surjective y
  rw [vertices_pre,vertex]
  exact h.post g

def restrict (h : Inverts W i) (T : SSet.{u}) : diagrams Y T ⟶ inverting W T :=
  fullLift _ (restriction_lands h T)

theorem restrict_inclusion (h : Inverts W i) (T : SSet.{u}) :
    restrict h T ≫ inclusion W T = (pre i).app T := rfl

theorem factors_iff [T.Quasicategory] (f : K ⟶ diagrams X T) :
    (∃ g : K ⟶ inverting W T, g ≫ inclusion W T = f) ↔ Inverts W (exchangeDiagrams f) := by
  rw [at_each]
  constructor
  · rintro ⟨g,rfl⟩ k
    exact full_at (g.app _ k)
  exact fun h => ⟨fullLift _ h,rfl⟩

end Marked
end
end WeakUnits.Geometry.Joyal
