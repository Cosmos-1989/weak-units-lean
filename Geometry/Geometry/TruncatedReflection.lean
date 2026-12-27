module
public import Geometry.TruncationTests

@[expose] public section

/-! # Testing equivalences by functorial replacement of arbitrary Θ-diagrams -/

namespace WeakUnits.Geometry.Sites
open CategoryTheory Opposite
open scoped Simplicial
noncomputable section
open Theta Theta.Site
variable {n : ℕ} {A B D T : Full (theta n)}

namespace Reflection
open Theta.Positive

def replacement (n : ℕ) : Full (theta n) ⥤ Full (theta n) where
  obj A := simplicial (Models.obj (read A))
  map a := transform (Models.map (readMap a))
  map_id A := congrArg transform (Models.map_id (read A))
  map_comp a b := congrArg transform (Models.map_seq (readMap a) (readMap b))

def unit (n : ℕ) : 𝟭 (Full (theta n)) ⟶ replacement n where
  app A := maps _ _ (Models.unit (read A))
  naturality _ _ f := read_injective (Models.natural (readMap f)).symm

theorem unit_mono (A : Full (theta n)) : Mono ((unit n).app A) :=
  (mono_iff _).mpr (Models.mono (read A))

theorem replaced (A : Full (theta n)) : spaces n ((replacement n).obj A) :=
  (model_iff _).mpr (Models.model _)

theorem universal (A : Full (theta n)) (h : spaces n T) :
    Small.Trivial (pre ((unit n).app A) T) :=
  (Small.trivial_iff _).mpr (Models.universal (read A) ((model_iff _).mp h))

def tested (n : ℕ) : MorphismProperty (Full (theta n)) :=
  fun _ _ a => ∀ T, spaces n T → Small.weak (pre a T)

theorem tested_iff (a : A ⟶ B) :
    tested n a ↔ ∀ T, spaces n T → Large.IsHomotopyEquivalence (pre a T) :=
  forall_congr' fun _ => forall_congr' fun k =>
    Small.weak_between _ (k.1.mapping B) (k.1.mapping A)

theorem read_test (a : A ⟶ B) :
    tested n a ↔ Models.Local (readMap a) := by
  rw [tested_iff]
  refine ⟨fun h T k => Small.equivalence.mp (h (simplicial T) ((model_iff _).mpr k)),
    fun h T k => Small.equivalence.mpr (h _ ((model_iff _).mp k))⟩

theorem on_models (a : A ⟶ B) (h : spaces n A) (k : spaces n B) :
    tested n a ↔ pointwise (theta n) a :=
  (read_test _).trans ((Models.local_iff ((model_iff _).mp h) ((model_iff _).mp k)).trans
    (pointwise_fibrant _ h.1.1 k.1.1).symm)

theorem detect (a : A ⟶ B) :
    tested n a ↔ pointwise (theta n) ((replacement n).map a) :=
  (read_test _).trans ((Models.detects _).trans
    (pointwise_fibrant ((replacement n).map a) (replaced A).1.1 (replaced B).1.1).symm)

theorem unit_tested (A : Full (theta n)) : tested n ((unit n).app A) :=
  (read_test _).mpr (Models.unit_local (read A))

theorem unit_weak (h : spaces n A) : pointwise (theta n) ((unit n).app A) :=
  (on_models _ h (replaced A)).mp (unit_tested A)

theorem coherent (A : Full (theta n)) :
    component ((replacement n).map ((unit n).app A)) =
      component ((unit n).app ((replacement n).obj A)) :=
  same.mpr (Models.coherent (read A))

end Reflection
end
end WeakUnits.Geometry.Sites
