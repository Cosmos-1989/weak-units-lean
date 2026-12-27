module
public import Geometry.GridPresentations
public import Mathlib.CategoryTheory.Localization.Equivalence

@[expose] public section

/-! # Ordinary localization of the multisimplicial diagram category -/

namespace WeakUnits.Geometry.Multi
open CategoryTheory Opposite
open scoped Simplicial
noncomputable section
open Theta.Positive.Rect (product)
variable {n : ℕ}

open Tamsamani

open Tamsamani.Recursive.Essential (Tuples T tuples_iff DK tupleSets)
open Tamsamani.Recursive (IsSet)
variable {A B : Rows n} {X Y Z : Space.{0} n}

open Ordinary (Relative RelFun DiagramInverses Change Zigzag)
open Tamsamani (DetectsWeak)
open ObjectProperty (homMk)

open Rezk.Kan (RelativeIso)

open Tamsamani.Coordinates (view)
open Tamsamani.Coordinates.Completion (resolve into)
open Theta.Positive.Rect.Multi (truncated Fold)
variable {F G H : Diagrams n}

open Tamsamani.Recursive.Essential (sets)
open Tamsamani.Coordinates (discretize)

open Tamsamani.Coordinates.Completion (Local)
open Theta.Positive.Rect.Direct (Iterated iterated_iff)

open Theta.Positive (Theory)
open Theta.Positive.Rect.Multi.Presentation (folded top)
open scoped WeakUnits.Geometry.Strings WeakUnits.Geometry.Sites
open WeakUnits.Geometry.Localization (Comparison compared)
namespace Global

variable (P : Sites.Presented (product n))

def tests : MorphismProperty (Diagrams n) := P.tested.inverseImage (diagrams n).functor

theorem targets (f : F ⟶ G) :
    tests P f ↔ ∀ H, P.models (indexed H) → Small.weak (pre f H) := by
  constructor
  · exact fun h H k => h (indexed H) k
  intro h T k
  obtain ⟨H,rfl⟩ := (diagrams n).functor.bijective_obj.2 T
  exact h H k

theorem unrestricted_test (f : F ⟶ G) :
    tests (unrestricted n) f ↔ tested n f := targets _ _

theorem evaluated (f : F ⟶ G) :
    Sites.pointwise (product n) (indexedMap f) ↔ ∀ i, Small.weak (f.app i) := by
  constructor
  · intro w i
    obtain ⟨p,e⟩ := tuple_onto i.unop
    change Small.weak (f.app (op i.unop))
    rw [← e]
    exact w (op p)
  exact fun w i => w (op (tuple n i.unop))

theorem detect (f : F ⟶ G) :
    tests P f ↔ ∀ i, Small.weak (((reflect P).map f).app i) := by
  rw [← evaluated]
  change P.tested (indexedMap f) ↔
    Sites.pointwise (product n) ((reflect P ⋙ (diagrams n).functor).map f)
  rw [commutes]
  exact P.detect _

theorem test_unit (F : Diagrams n) : tests P ((embed P).app F) := by
  apply (targets _ _).mpr
  intro H k
  have e : Sites.Fibrant (indexed H) := P.agrees.fibrant k
  exact (Small.weak_between _ (Sites.Fibrant.mapping e _) (Sites.Fibrant.mapping e _)).mpr
    (Small.equivalence.mpr (Pasting.HEquiv.of_trivial
      ((Small.trivial_iff _).mp (universal P F k))))

theorem on_model (h : P.models (indexed F)) (i) :
    Small.weak (((embed P).app F).app i) :=
  (evaluated _).mp ((P.on_models _ h (replaced P F)).mp (test_unit P F)) i

abbrev project := (diagrams n).functor ⋙ P.realize

theorem test_iff (f : F ⟶ G) : tests P f ↔ IsIso ((project P).map f) := P.test_iff _

instance : (project P).IsLocalization (tests P) := by
  refine Functor.IsLocalization.of_equivalence_source P.realize P.tested
    (project P) (tests P) (diagrams n).toEquivalence.symm ?_
    (fun _ _ f k => (test_iff P f).mp k) ?_
  · intro A B f h
    apply (tests P).le_isoClosure
    let Q := fun D : Sites.Full (product n) ⥤ Sites.Full (product n) => P.tested (D.map f)
    exact (congrArg Q (diagrams n).counit_eq).mpr h
  · exact (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight (diagrams n).toEquivalence.counitIso _ ≪≫ Functor.leftUnitor _

def standard : (tests P).Localization ≌ P.Local :=
  CategoryTheory.Localization.equivalenceFromModel (project P) (tests P)

theorem nfold (n : ℕ) : (project (unrestricted n)).IsLocalization (tested n) := by
  have e : tests (unrestricted n) = tested n :=
    funext fun _ => funext fun _ => funext fun f => propext (unrestricted_test f)
  rw [← e]
  infer_instance

end Global
end
end WeakUnits.Geometry.Multi
