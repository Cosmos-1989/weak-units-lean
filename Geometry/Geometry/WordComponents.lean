module
public import Geometry.ExactLocalization

@[expose] public section

/-! # Words compute the components of every localized mapping space, naturally in relative functors -/

namespace WeakUnits.Geometry.Localization
open CategoryTheory Opposite Categories Bisimplicial
open scoped Simplicial
noncomputable section
open Ordinary (Relative RelFun)
variable {C D E : Relative.{1,0}} {T K : SSet.{1}}
open Rezk.Kan hiding pre post
open Joyal.Marked (Inverts ExtensionTest IsLocalization inverting)
open SimplicialHo (Inverses Categorical Pair diagrams Related)

open NerveCodes (realize codes decode onNerve)
variable [(weak C).IsMultiplicative] [(weak D).IsMultiplicative]

def componentEquivalence (C : Relative.{1,0}) [(weak C).IsMultiplicative] :
    Words C ≌ HoCat C := (wordHo C).trans (toComponents C)

theorem component_natural (F : RelFun C D) :
    (componentEquivalence C).functor ⋙ ho F =
      Categories.functor F.induced ⋙ (componentEquivalence D).functor := by
  change (fromWords C ⋙ (toComponents C).functor) ⋙ ho F =
    Categories.functor F.induced ⋙ fromWords D ⋙ (toComponents D).functor
  rw [Functor.assoc,← respects_map,← Functor.assoc,word_natural,Functor.assoc]

def wordComponents (x y : C.Obj) :
    C.loc.Hom x y ≃ SSet.π₀ (HomSpace x y) :=
  ((wordHo C).fullyFaithfulFunctor.homEquiv
    (X := ⟨x⟩) (Y := ⟨y⟩)).trans (quasiHom x y).symm

theorem components_arrow (x y : C.Obj) (t : C.loc.Hom x y) :
    quasiHom x y (wordComponents x y t) =
      (fromWords C).map (X := ⟨x⟩) (Y := ⟨y⟩) t :=
  (quasiHom x y).apply_symm_apply _

theorem components_seg (x y : C.Obj) (t : C.loc.Hom x y) :
    hom x y (wordComponents x y t) =
      (componentEquivalence C).functor.map (X := ⟨x⟩) (Y := ⟨y⟩) t := by
  rw [← respects_hom,components_arrow]
  rfl

theorem wordComponents_map (F : RelFun C D) (x y : C.Obj) (t : C.loc.Hom x y) :
    SSet.mapπ₀ (onHom F x y) (wordComponents x y t) =
      wordComponents (F.obj x) (F.obj y) (F.induced.map t) := by
  apply (quasiHom _ _).injective
  apply (cancel_epi (eqToHom (quasiImage_map F x))).mp
  rw [← map_quasiHom,components_arrow]
  erw [components_arrow (C := D) (F.obj x) (F.obj y) (F.induced.map t)]
  have d := (eqToHom (word_natural F)).naturality (X := ⟨x⟩) (Y := ⟨y⟩) t
  rw [eqToHom_app,eqToHom_app] at d
  exact d

theorem wordComponents_id (x : C.Obj) :
    quasiHom x x (wordComponents x x (C.loc.one x)) = 𝟙 _ :=
  (components_arrow _ _ _).trans ((fromWords C).map_id ⟨x⟩)

theorem wordComponents_comp {x y z : C.Obj} (f : C.loc.Hom x y) (g : C.loc.Hom y z) :
    quasiHom x z (wordComponents x z (C.loc.mul f g)) =
      quasiHom x y (wordComponents x y f) ≫ quasiHom y z (wordComponents y z g) := by
  rw [components_arrow,components_arrow,components_arrow]
  exact (fromWords C).map_comp (X := ⟨x⟩) (Y := ⟨y⟩) (Z := ⟨z⟩) f g

end
end WeakUnits.Geometry.Localization
