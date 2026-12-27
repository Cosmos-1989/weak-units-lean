module
public import Geometry.GridMapping

@[expose] public section

/-! # Enriched extension across the recursive multisimplicial unit -/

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

def Folded (H : Diagrams n) := Iterated n (presheaf H)

theorem folded_iff (H : Diagrams n) : Folded H ↔ Fold n (presheaf H) :=
  iterated_iff _

theorem Folded.kan (h : Folded H) (F : Diagrams n) : SSet.KanComplex (Mapping F H) :=
  Sites.Fibrant.mapping ((Sites.fibrant_iff _).mpr ((folded_iff _).mp h).injective) _

def tested (n : ℕ) : MorphismProperty (Diagrams n) :=
  fun _ _ f => ∀ H, Folded H → Small.weak (pre f H)

theorem tested_iff (a : F ⟶ G) :
    tested n a ↔ ∀ H, Folded H → Large.IsHomotopyEquivalence (pre a H) :=
  forall_congr' fun _ => forall_congr' fun k =>
    Small.weak_between _ (k.kan G) (k.kan F)

theorem read_test (a : F ⟶ G) : tested n a ↔ Local (presheafMap a) := by
  rw [tested_iff]
  refine ⟨fun h U k => ?_,fun h V k => Small.equivalence.mpr (h ((folded_iff _).mp k))⟩
  have p (T : Sites.Full (product n)) (l : Fold n (Sites.read T)) :
      Pasting.HEquiv ((presheafMap a).into (Sites.read T)) := by
    obtain ⟨V,rfl⟩ := (diagrams n).functor.bijective_obj.2 T
    exact Small.equivalence.mp (h V ((folded_iff _).mpr l))
  exact p (Sites.simplicial U) k

def preIso {A B : Sites.Full (product n)} (u : A ≅ B) (T : Sites.Full (product n)) :
    Pasting.SimpIso ((Sites.read B).maps (Sites.read T)) ((Sites.read A).maps (Sites.read T)) where
  «to» := (Sites.readMap u.hom).into (Sites.read T)
  inv := (Sites.readMap u.inv).into (Sites.read T)
  left z := congrArg (fun a : B ⟶ B => ((Sites.readMap a).into (Sites.read T)).app z)
    u.inv_hom_id
  right z := congrArg (fun a : A ⟶ A => ((Sites.readMap a).into (Sites.read T)).app z)
    u.hom_inv_id

theorem unit_mono (F : Diagrams n) : Mono ((unit n).app F) := by
  let b := (eqToIso (completed n).symm).app F
  have t : (diagrams n).functor.map ((unit n).app F) = (intoResolution n).app F ≫ b.hom :=
    NatTrans.congr_app (unit_map n) F
  have : Mono ((intoResolution n).app F) :=
    (Sites.mono_iff _).mpr (Coordinates.Completion.mono (presheaf F))
  have e : Mono ((diagrams n).functor.map ((unit n).app F)) := t ▸ inferInstanceAs
    (Mono ((intoResolution n).app F ≫ b.hom))
  exact (diagrams n).functor.mono_of_mono_map e

theorem universal (F : Diagrams n) (k : Folded H) :
    Small.Trivial (pre ((unit n).app F) H) := by
  let b := (eqToIso (completed n).symm).app F
  have t : (diagrams n).functor.map ((unit n).app F) = (intoResolution n).app F ≫ b.hom :=
    NatTrans.congr_app (unit_map n) F
  unfold pre
  rw [t,Small.trivial_iff]
  change Pasting.TrivialFibration (((Sites.readMap b.hom).into (presheaf H)).thenMap
    ((into (presheaf F)).into (presheaf H)))
  exact fun i => Pasting.TrivialFibration.seq
    (preIso b ((diagrams n).functor.obj H)).trivial
    (Coordinates.Completion.universal (presheaf F) ((folded_iff _).mp k)) i

theorem discrete_test {X Y : (tamsamani n).Obj} (f : (tamsamani n).Hom X Y) :
    (tamsamani n).weak f ↔ tested n ((j n).map f.hom) := by
  rw [read_test]
  have h : T (joint ((j n).obj X.obj)) := (tuples_iff _).mp X.property
  have k : T (joint ((j n).obj Y.obj)) := (tuples_iff _).mp Y.property
  exact (Coordinates.Completion.discrete_mapping_test h k (presheafMap ((j n).map f.hom))).symm

end
end WeakUnits.Geometry.Multi
