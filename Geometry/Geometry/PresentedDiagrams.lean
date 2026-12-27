module
public import Geometry.PresheafProjection
public import WeakUnits.GlobalCompletion

@[expose] public section

/-! # A small presentation of a class of simplicial presheaves -/

namespace WeakUnits.Geometry.Sites
open CategoryTheory Opposite
open scoped Simplicial
noncomputable section
open Theta Theta.Site Theta.Positive
variable {I : Theta.Cat} {A B T : Full I}

/-- Choose the geometric formulation of the object conditions and a family
of tests proving them. All maps in the full subcategory are retained. -/
structure Presented (I : Theta.Cat) where
  models : ObjectProperty (Full I)
  condition : Pre I → Prop
  theory : Theory condition
  agrees : Describes models condition

namespace Presented
variable (P : Presented I)

def replacement : Full I ⥤ Full I where
  obj A := simplicial (P.theory.obj (read A))
  map a := transform (P.theory.map (readMap a))
  map_id A := congrArg transform (P.theory.map_id (read A))
  map_comp a b := congrArg transform (P.theory.map_seq (readMap a) (readMap b))

def unit : 𝟭 (Full I) ⟶ P.replacement where
  app A := maps _ _ (P.theory.unit (read A))
  naturality _ _ f := read_injective (P.theory.natural (readMap f)).symm

theorem unit_mono (A : Full I) : Mono (P.unit.app A) :=
  (mono_iff _).mpr (P.theory.mono (read A))

theorem replaced (A : Full I) : P.models (P.replacement.obj A) :=
  (P.agrees.objects _).mpr (P.theory.model _)

theorem universal (A : Full I) (h : P.models T) :
    Small.Trivial (pre (P.unit.app A) T) :=
  (Small.trivial_iff _).mpr (P.theory.universal (read A) ((P.agrees.objects _).mp h))

def tested : MorphismProperty (Full I) :=
  fun _ _ a => ∀ T, P.models T → Small.weak (pre a T)

theorem tested_iff (a : A ⟶ B) :
    P.tested a ↔ ∀ T, P.models T → Large.IsHomotopyEquivalence (pre a T) :=
  forall_congr' fun _ => forall_congr' fun k =>
    Small.weak_between _ (Sites.Fibrant.mapping (P.agrees.fibrant k) B) (Sites.Fibrant.mapping (P.agrees.fibrant k) A)

theorem read_test (a : A ⟶ B) :
    P.tested a ↔ Theory.Local P.condition (readMap a) := by
  rw [P.tested_iff]
  refine ⟨fun h T k => Small.equivalence.mp (h (simplicial T) ((P.agrees.objects _).mpr k)),
    fun h T k => Small.equivalence.mpr (h _ ((P.agrees.objects _).mp k))⟩

theorem on_models (a : A ⟶ B) (h : P.models A) (k : P.models B) :
    P.tested a ↔ pointwise I a :=
  (P.read_test _).trans ((P.theory.local_iff ((P.agrees.objects _).mp h)
    ((P.agrees.objects _).mp k)).trans
      (pointwise_fibrant _ (P.agrees.fibrant h) (P.agrees.fibrant k)).symm)

theorem detect (a : A ⟶ B) :
    P.tested a ↔ pointwise I (P.replacement.map a) :=
  (P.read_test _).trans ((P.theory.detects _).trans
    (pointwise_fibrant (P.replacement.map a) (P.agrees.fibrant (P.replaced A))
      (P.agrees.fibrant (P.replaced B))).symm)

theorem unit_tested (A : Full I) : P.tested (P.unit.app A) :=
  (P.read_test _).mpr (P.theory.unit_local (read A))

theorem unit_weak (h : P.models A) : pointwise I (P.unit.app A) :=
  (P.on_models _ h (P.replaced A)).mp (P.unit_tested A)

theorem coherent (A : Full I) :
    component (P.replacement.map (P.unit.app A)) =
      component (P.unit.app (P.replacement.obj A)) :=
  same.mpr (P.theory.coherent (read A))

end Presented
end
end WeakUnits.Geometry.Sites
