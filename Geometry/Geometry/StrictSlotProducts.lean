module
public import Geometry.SlotProductsOverBase

@[expose] public section

/-! # Lemma 4.1 over the full subcategories of strict base charts in both dimensions -/
namespace WeakUnits.Geometry.Subdivision.SlotCuts
open CategoryTheory
open StrictTower StrictComputad Universal
open Rewriting (planeBook spaceBook)
noncomputable section
variable (P : Globes.Internal.Computad)
namespace Plane
variable (x : (Globes.cells 3 2).obj P.H)

abbrev index := (PlaneCuts.identify P x).functor ⋙ (Planes.identifyBase P.partitions (P.box x)).functor
abbrev slots := Planar.Slots (P.planar x)
abbrev chainDiagram : PlaneCuts.Base P x ⥤ Cat.{0,0} :=
  index P x ⋙ products (K := planeBook P.syntax₂) (a := (P.planar x).principal.val) (slots P x)

def lemma_4_1 :
    IsoCat (All P (P.planeArrow x)) (Grothendieck (chainDiagram P x)) :=
  identify (K := planeBook P.syntax₂) (a := (P.planar x).principal.val) (slots P x) (index P x)
    (PlaneCuts.lemma_4_1 P x)

theorem projection :
    (lemma_4_1 P x).functor ⋙ Grothendieck.forget (chainDiagram P x) = PlaneCuts.forgetCuts P x :=
  (identify_projection (K := planeBook P.syntax₂) (a := (P.planar x).principal.val) (slots P x)
    (index P x) (PlaneCuts.lemma_4_1 P x)).trans (PlaneCuts.projection P x)

abbrev atBase (b : PlaneCuts.Base P x) :=
  Product (K := planeBook P.syntax₂) (a := (P.planar x).principal.val) (slots P x) ((index P x).obj b)

theorem restriction {b c : PlaneCuts.Base P x} (f : b ⟶ c) (s : atBase P x b)
    (i : (slots P x).J ((index P x).obj c)) :
    let e := leOfHom ((index P x).map f)
    (((chainDiagram P x).map f).toFunctor.obj s i).val =
      Set.Ioo ⊥ ⊤ ∩ pull (K := planeBook P.syntax₂) (a := (P.planar x).principal.val)
        ((slots P x).incl e i) '' (s ((slots P x).parent e i)).val :=
  transition (K := planeBook P.syntax₂) (a := (P.planar x).principal.val) (slots P x) ((index P x).map f) s i

end Plane

namespace Space
variable (x : (Globes.cells 3 3).obj P.T)

abbrev index := (VolumeCuts.identify P x).functor ⋙ (Volumes.identifyBase P.partitions (P.cube x)).functor
abbrev slots := Spatial.Slots (P.spatial x)
abbrev chainDiagram : VolumeCuts.Base P x ⥤ Cat.{0,0} :=
  index P x ⋙ products (K := spaceBook P.syntax₃) (a := (P.top x).val) (slots P x)

def lemma_4_1 :
    IsoCat (All P (P.volume x)) (Grothendieck (chainDiagram P x)) :=
  identify (K := spaceBook P.syntax₃) (a := (P.top x).val) (slots P x) (index P x)
    (VolumeCuts.lemma_4_1 P x)

theorem projection :
    (lemma_4_1 P x).functor ⋙ Grothendieck.forget (chainDiagram P x) = VolumeCuts.forgetCuts P x :=
  (identify_projection (K := spaceBook P.syntax₃) (a := (P.top x).val) (slots P x)
    (index P x) (VolumeCuts.lemma_4_1 P x)).trans (VolumeCuts.projection P x)

abbrev atBase (b : VolumeCuts.Base P x) :=
  Product (K := spaceBook P.syntax₃) (a := (P.top x).val) (slots P x) ((index P x).obj b)

theorem restriction {b c : VolumeCuts.Base P x} (f : b ⟶ c) (s : atBase P x b)
    (i : (slots P x).J ((index P x).obj c)) :
    let e := leOfHom ((index P x).map f)
    (((chainDiagram P x).map f).toFunctor.obj s i).val =
      Set.Ioo ⊥ ⊤ ∩ pull (K := spaceBook P.syntax₃) (a := (P.top x).val)
        ((slots P x).incl e i) '' (s ((slots P x).parent e i)).val :=
  transition (K := spaceBook P.syntax₃) (a := (P.top x).val) (slots P x) ((index P x).map f) s i

end Space

end
end WeakUnits.Geometry.Subdivision.SlotCuts
