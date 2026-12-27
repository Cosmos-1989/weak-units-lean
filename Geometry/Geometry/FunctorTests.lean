module
public import Geometry.CategoricalInterval

@[expose] public section

/-! # Tests by arbitrary functor simplicial sets in each variable -/

namespace WeakUnits.Geometry.SimplicialHo
open CategoryTheory Opposite SSet MonoidalCategory
open scoped Simplicial
noncomputable section
universe u
variable {K L P : SSet.{u}}

open MonoidalClosed
variable {f g : K ⟶ L} {s : L ⟶ K}

theorem Related.before (d : Related f g) (T : SSet.{u}) :
    Related ((pre f).app T) ((pre g).app T) := by
  obtain ⟨w,rfl,rfl⟩ := d
  exact ⟨SimplicialHo.before w T,before_at w T 0,before_at w T 1⟩

theorem Related.after (d : Related f g) (T : SSet.{u}) :
    Related ((ihom T).map f) ((ihom T).map g) := by
  obtain ⟨w,rfl,rfl⟩ := d
  exact ⟨SimplicialHo.after T w,after_at T w 0,after_at T w 1⟩

theorem Inverses.before (d : Inverses f s) (T : SSet.{u}) :
    Inverses ((pre f).app T) ((pre s).app T) := by
  constructor
  · simpa only [pre_id,pre_map,NatTrans.id_app,NatTrans.comp_app] using d.counit.before T
  simpa only [pre_id,pre_map,NatTrans.id_app,NatTrans.comp_app] using d.unit.before T

theorem Inverses.after (d : Inverses f s) (T : SSet.{u}) :
    Inverses ((ihom T).map f) ((ihom T).map s) := by
  constructor
  · rw [← (ihom T).map_id K,← (ihom T).map_comp f s]
    exact d.unit.after T
  rw [← (ihom T).map_id L,← (ihom T).map_comp s f]
  exact d.counit.after T

/-- Testing against all quasicategories, using the homotopy categories
of Mathlib's internal homs. -/
def Categorical (f : K ⟶ L) : Prop :=
  ∀ (T : SSet.{u}), T.Quasicategory →
    (mapHomotopyCategory ((pre f).app T)).IsEquivalence

theorem Inverses.categorical (d : Inverses f s) : Categorical f :=
  fun T _ => (d.before T).equivalence.isEquivalence_functor

theorem Inverses.post (d : Inverses f s) (T : SSet.{u}) :
    (mapHomotopyCategory ((ihom T).map f)).IsEquivalence :=
  (d.after T).equivalence.isEquivalence_functor

end
end WeakUnits.Geometry.SimplicialHo
