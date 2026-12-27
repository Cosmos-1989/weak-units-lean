module
public import Geometry.GridModels

@[expose] public section

/-! # Discrete inclusion and recursive completion on standard multisimplicial diagrams -/

namespace WeakUnits.Geometry.Multi
open CategoryTheory Opposite
open scoped Simplicial
noncomputable section
open Theta.Positive.Rect (product)
variable {n : ℕ}

open Tamsamani

open Tamsamani.Recursive.Essential (Tuples T tuples_iff DK tupleSets)
open Tamsamani.Recursive (IsSet)
variable {A B D : Rows n} {X Y Z : Space.{0} n}

open Ordinary (Relative RelFun DiagramInverses Change Zigzag)
open Tamsamani (DetectsWeak)
open ObjectProperty (homMk)

open Rezk.Kan (RelativeIso)

open Tamsamani.Coordinates (view)
open Tamsamani.Coordinates.Completion (resolve into)
open Theta.Positive.Rect.Multi (truncated Fold)
variable {F G H : Diagrams n}

def j (n : ℕ) : Sets n ⥤ Diagrams n :=
  (Functor.whiskeringRight _ _ _).obj (Functor.const SimplexCategoryᵒᵖ)

def presheaf (F : Diagrams n) : Theta.Pre (product n) := Sites.read ((diagrams n).functor.obj F)

def presheafMap (f : F ⟶ G) : Theta.Transform (presheaf F) (presheaf G) :=
  Sites.readMap ((diagrams n).functor.map f)

def joint (F : Diagrams n) := view (presheaf F)

def jointMap (f : F ⟶ G) : Hom (joint F) (joint G) :=
  Coordinates.readMap (presheafMap f)

theorem j_obj (A : Sets n) : joint ((j n).obj A) = expand ((rows n).functor.obj A) := rfl

theorem j_map {A B : Sets n} (f : A ⟶ B) :
    jointMap ((j n).map f) = expandMap ((rows n).functor.map f) := rfl

def resolved (n : ℕ) : Diagrams n ⥤ Sites.Full (product n) where
  obj F := Sites.simplicial ((resolve n).obj (joint F))
  map f := Sites.transform ((resolve n).map (jointMap f))
  map_id F := congrArg Sites.transform ((resolve n).one (joint F))
  map_comp f g := congrArg Sites.transform ((resolve n).mul (jointMap f) (jointMap g))

def completion (n : ℕ) : Diagrams n ⥤ Diagrams n :=
  resolved n ⋙ (diagrams n).inverse

theorem completed (n : ℕ) : completion n ⋙ (diagrams n).functor = resolved n := by
  rw [completion,Functor.assoc,IsoCat.counit_eq,Functor.comp_id]

def intoResolution (n : ℕ) : (diagrams n).functor ⟶ resolved n where
  app F := Sites.maps _ _ (into (presheaf F))
  naturality _ _ f := Sites.read_injective (Coordinates.Completion.into_natural (presheafMap f))

/-- The unit is defined on all diagrams. Its values on complete objects
are pointwise equivalences. -/
def unit (n : ℕ) : 𝟭 (Diagrams n) ⟶ completion n :=
  ((Functor.whiskeringRight _ _ _).obj (diagrams n).functor).preimage
    (intoResolution n ≫ eqToHom (completed n).symm)

theorem unit_map (n : ℕ) :
    Functor.whiskerRight (unit n) (diagrams n).functor =
      intoResolution n ≫ eqToHom (completed n).symm :=
  ((Functor.whiskeringRight _ _ _).obj (diagrams n).functor).map_preimage
    (X := 𝟭 (Diagrams n)) (Y := completion n) _

theorem recovers (F : Diagrams n) (h : Fold n (presheaf F)) :
    Sites.pointwise (product n) ((intoResolution n).app F) :=
  fun i => (Small.weak_iff _).mpr (Pasting.KanTest.of_equiv
    (Coordinates.Completion.into_equiv h i.unop))

theorem unit_weak (F : Diagrams n) (h : Fold n (presheaf F)) (i) :
    Small.weak (((unit n).app F).app i) := by
  obtain ⟨p,e⟩ := tuple_onto i.unop
  change Small.weak (((unit n).app F).app (op i.unop))
  rw [← e]
  let b := (eqToIso (completed n).symm).app F
  have t : (diagrams n).functor.map ((unit n).app F) = (intoResolution n).app F ≫ b.hom :=
    NatTrans.congr_app (unit_map n) F
  change Small.weak (((diagrams n).functor.map ((unit n).app F)).app (op p))
  rw [t,NatTrans.comp_app,Small.weak_iff,Sites.extract_comp]
  exact Pasting.KanTest.comp ((Small.weak_iff _).mp (recovers F h _))
    (Sites.Extension.iso_test (b.app _))

end
end WeakUnits.Geometry.Multi
