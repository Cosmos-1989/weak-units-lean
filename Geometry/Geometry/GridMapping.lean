module
public import Geometry.GridResults
public import WeakUnits.TamMappingTests

@[expose] public section

/-! # Mapping spaces on the ordinary product of simplex categories -/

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

open MonoidalCategory
variable {K L : SSet.{0}}

def tensor (F : Diagrams n) (K : SSet.{0}) : Diagrams n where
  obj i := F.obj i ⊗ K
  map d := F.map d ▷ K
  map_id i := by rw [F.map_id,id_whiskerRight]
  map_comp d e := by rw [F.map_comp,comp_whiskerRight]

def tensorMap (a : F ⟶ G) (b : K ⟶ L) : tensor F K ⟶ tensor G L where
  app i := a.app i ⊗ₘ b
  naturality i j d := by
    change (F.map d ▷ K) ≫ (a.app j ⊗ₘ b) = (a.app i ⊗ₘ b) ≫ (G.map d ▷ L)
    rw [← tensorHom_id,← tensorHom_id,tensorHom_comp_tensorHom,tensorHom_comp_tensorHom,
      Category.id_comp,Category.comp_id,a.naturality]

abbrev Mapping (F G : Diagrams n) :=
  Sites.Mapping ((diagrams n).functor.obj F) ((diagrams n).functor.obj G)

def pre (a : F ⟶ G) (H : Diagrams n) : Mapping G H ⟶ Mapping F H :=
  Sites.pre ((diagrams n).functor.map a) ((diagrams n).functor.obj H)

def post (F : Diagrams n) (a : G ⟶ H) : Mapping F G ⟶ Mapping F H :=
  Sites.post ((diagrams n).functor.obj F) ((diagrams n).functor.map a)

def arrowEquiv (F G : Diagrams n) :
    (F ⟶ G) ≃ ((diagrams n).functor.obj F ⟶ (diagrams n).functor.obj G) where
  toFun := (diagrams n).functor.map
  invFun := (diagrams n).functor.preimage
  left_inv _ := (diagrams n).functor.map_injective ((diagrams n).functor.map_preimage _)
  right_inv _ := (diagrams n).functor.map_preimage _

def represent (F G : Diagrams n) (K : SSet.{0}) : (K ⟶ Mapping F G) ≃ (tensor F K ⟶ G) :=
  (Sites.represent _ _ _).trans (arrowEquiv (tensor F K) G).symm

def vertices (F G : Diagrams n) : (F ⟶ G) ≃ (Mapping F G) _⦋0⦌ :=
  (arrowEquiv _ _).trans (Sites.vertices _ _)

theorem read_represent (f : K ⟶ Mapping F G) :
    (diagrams n).functor.map (represent F G K f) = Sites.represent _ _ K f :=
  (arrowEquiv _ _).apply_symm_apply _

theorem parameter (f : K ⟶ Mapping F G) (g : L ⟶ K) :
    represent F G L (g ≫ f) = tensorMap (𝟙 F) g ≫ represent F G K f := by
  apply (diagrams n).functor.map_injective
  rw [Functor.map_comp,read_represent,read_represent]
  rfl

theorem precompose (f : K ⟶ Mapping G H) (a : F ⟶ G) :
    represent F H K (f ≫ pre a H) = tensorMap a (𝟙 K) ≫ represent G H K f := by
  apply (diagrams n).functor.map_injective
  rw [Functor.map_comp,read_represent,read_represent]
  rfl

theorem postcompose (f : K ⟶ Mapping F G) (a : G ⟶ H) :
    represent F H K (f ≫ post F a) = represent F G K f ≫ a := by
  apply (diagrams n).functor.map_injective
  rw [Functor.map_comp,read_represent,read_represent]
  rfl

end
end WeakUnits.Geometry.Multi
