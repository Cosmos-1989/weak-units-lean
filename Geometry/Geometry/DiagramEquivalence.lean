module
public import Geometry.ReadSimplicialSpaces

@[expose] public section

/-! # Equivalence with the category of simplicial objects in simplicial sets -/

namespace WeakUnits.Geometry.Bisimplicial
open CategoryTheory Opposite Tamsamani
open scoped Simplicial
noncomputable section
universe u v
open Rezk.Kan.Rows (act level)
open Large (simplex delta)
variable {X Y Z : Space.{u} 1}

variable {A B C : Diagram.{u}}

theorem adj_pre (f : Tamsamani.Hom X Y) (t : Tamsamani.Hom Y (read A)) :
    adj X A (f.comp t) = induced f ≫ adj Y A t := rfl

theorem adj_post (t : Tamsamani.Hom X (read A)) (f : A ⟶ B) :
    adj X B (t.comp (readMap f)) = adj X A t ≫ f := rfl

def counit (A : Diagram.{u}) : write (read A) ≅ A :=
  NatIso.ofComponents (fun a =>
    NatIso.ofComponents (fun b =>
      (show ((write (read A)).obj a).obj b ≃ (A.obj a).obj b from Equiv.refl _).toIso)
      (fun d => by
        apply ConcreteCategory.hom_ext
        intro x
        exact ConcreteCategory.congr_hom
          (((toDiagram (.id (read A))).app a).naturality d) x))
    (fun d => (toDiagram (.id (read A))).naturality d)

theorem counit_naturality (f : A ⟶ B) :
    induced (readMap f) ≫ (counit B).hom = (counit A).hom ≫ f := rfl

structure Joint where
  val : Space.{u} 1

instance : Category (Joint.{u}) where
  Hom A B := Tamsamani.Hom A.val B.val
  id A := .id A.val
  comp := Tamsamani.Hom.comp
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

def toDiagrams : Joint.{u} ⥤ Diagram.{u} where
  obj X := write X.val
  map f := induced f
  map_id _ := rfl
  map_comp _ _ := rfl

def toJoint : Diagram.{u} ⥤ Joint.{u} where
  obj A := ⟨read A⟩
  map f := readMap f
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Both functors are the identity on the underlying doubly indexed families. -/
def equivalence : Joint.{u} ≌ Diagram.{u} where
  functor := toDiagrams
  inverse := toJoint
  unitIso := NatIso.ofComponents (fun X =>
    ⟨unit X.val,retract X.val,unit_retract _,retract_unit _⟩) (fun _ => rfl)
  counitIso := NatIso.ofComponents counit (fun f => counit_naturality f)
  functor_unitIso_comp _ := rfl

end
end WeakUnits.Geometry.Bisimplicial
