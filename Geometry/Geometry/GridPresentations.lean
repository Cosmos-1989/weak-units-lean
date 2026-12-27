module
public import Geometry.PresentedComparison
public import Geometry.GridDetection

@[expose] public section

/-! # Global injective completions of multisimplicial diagrams -/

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

def unrestricted (n : ℕ) : Sites.Presented (product n) where
  models F := Iterated n (Sites.read F)
  condition := Fold n
  theory := folded n
  agrees :=
    { objects := fun _ => iterated_iff _
      fibrant := fun h => (Sites.fibrant_iff _).mpr ((iterated_iff _).mp h).injective }

def truncatedGrid (n : ℕ) : Sites.Presented (product n) where
  models := Sites.iterated n
  condition := (truncated n).member
  theory := top n
  agrees := Sites.iterated_description n

abbrev indexed (F : Diagrams n) := (diagrams n).functor.obj F
abbrev indexedMap (f : F ⟶ G) := (diagrams n).functor.map f

variable (P : Sites.Presented (product n))

def reflect : Diagrams n ⥤ Diagrams n :=
  (diagrams n).functor ⋙ P.replacement ⋙ (diagrams n).inverse

theorem commutes :
    reflect P ⋙ (diagrams n).functor = (diagrams n).functor ⋙ P.replacement := by
  rw [reflect,Functor.assoc,Functor.assoc,IsoCat.counit_eq,Functor.comp_id]

def embed : 𝟭 (Diagrams n) ⟶ reflect P :=
  ((Functor.whiskeringRight _ _ _).obj (diagrams n).functor).preimage
    (Functor.whiskerLeft (diagrams n).functor P.unit ≫ eqToHom (commutes P).symm)

theorem embed_map :
    Functor.whiskerRight (embed P) (diagrams n).functor =
      Functor.whiskerLeft (diagrams n).functor P.unit ≫ eqToHom (commutes P).symm :=
  ((Functor.whiskeringRight _ _ _).obj (diagrams n).functor).map_preimage
    (X := 𝟭 (Diagrams n)) (Y := reflect P) _

theorem replaced (F : Diagrams n) : P.models (indexed ((reflect P).obj F)) := by
  change P.models ((reflect P ⋙ (diagrams n).functor).obj F)
  rw [commutes]
  exact P.replaced _

theorem monic (F : Diagrams n) : Mono ((embed P).app F) := by
  let b := (eqToIso (commutes P).symm).app F
  have t : indexedMap ((embed P).app F) = P.unit.app (indexed F) ≫ b.hom :=
    NatTrans.congr_app (embed_map P) F
  have : Mono (P.unit.app (indexed F)) := P.unit_mono _
  have e : Mono (indexedMap ((embed P).app F)) := t ▸ inferInstanceAs
    (Mono (P.unit.app (indexed F) ≫ b.hom))
  exact (diagrams n).functor.mono_of_mono_map e

theorem universal (F : Diagrams n) (k : P.models (indexed H)) :
    Small.Trivial (pre ((embed P).app F) H) := by
  let b := (eqToIso (commutes P).symm).app F
  have t : (diagrams n).functor.map ((embed P).app F) = P.unit.app (indexed F) ≫ b.hom :=
    NatTrans.congr_app (embed_map P) F
  unfold pre
  rw [t,Small.trivial_iff]
  change Pasting.TrivialFibration (((Sites.readMap b.hom).into (presheaf H)).thenMap
    ((P.theory.unit (presheaf F)).into (presheaf H)))
  exact fun i => Pasting.TrivialFibration.seq
    (preIso b (indexed H)).trivial
    (P.theory.universal (presheaf F) ((P.agrees.objects _).mp k)) i

end Global
end
end WeakUnits.Geometry.Multi
