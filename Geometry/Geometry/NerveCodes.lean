module
public import Geometry.CategoricalInterval
public import Mathlib.AlgebraicTopology.SimplicialSet.NerveAdjunction

@[expose] public section

/-! # Nerve adjunction with the edge formula and descent of interval homotopies -/

namespace WeakUnits.Geometry.NerveCodes
open CategoryTheory Opposite SSet
open scoped Simplicial
noncomputable section
universe u
variable {X Y : SSet.{u}} {E : Type u} [SmallCategory E]

open Truncated.HomotopyCategory

def truncEquiv (X : SSet.{u}) (E : Type u) [SmallCategory E] :
    (X ⟶ nerve E) ≃ ((truncation 2).obj X ⟶ (truncation 2).obj (nerve E)) :=
  (Iso.homCongr (Iso.refl X) ((nerve E).isoCoskOfIsCoskeletal 2)).trans
    ((coskAdj 2).homEquiv X ((truncation 2).obj (nerve E))).symm

theorem truncEquiv_apply (f : X ⟶ nerve E) : truncEquiv X E f = (truncation 2).map f := by
  apply ((coskAdj 2).homEquiv X ((truncation 2).obj (nerve E))).injective
  change (coskAdj 2).homEquiv _ _ (((coskAdj 2).homEquiv _ _).symm _) = _
  rw [Equiv.apply_symm_apply, ← Category.comp_id ((truncation 2).map f),
    Adjunction.homEquiv_naturality_left, Adjunction.homEquiv_id]
  exact Category.id_comp _

def codes (X : SSet.{u}) (E : Type u) [SmallCategory E] :
    (X.HomotopyCategory ⥤ E) ≃ (X ⟶ nerve E) :=
  functorEquiv.trans (truncEquiv X E).symm

theorem code_edge (F : X.HomotopyCategory ⥤ E) {x y} (e : X.Edge x y) :
    (codes X E F).app _ e.edge = ComposableArrows.mk₁ (F.map (SSet.HomotopyCategory.homMk e)) := by
  have d : (truncation 2).map (codes X E F) = homToNerveMk F := by
    rw [← truncEquiv_apply]
    exact (truncEquiv X E).apply_symm_apply _
  exact (congrArg (fun t : (truncation 2).obj X ⟶ (truncation 2).obj (nerve E) =>
    t.app (op ⟨⦋1⦌,by simp⟩) e.toTruncated.edge) d).trans (homToNerveMk_app_edge F e.toTruncated)

def decode (f : X ⟶ nerve E) : X.HomotopyCategory ⥤ E := (codes X E).symm f

theorem decode_eq (f : X ⟶ nerve E) :
    decode f = descOfTruncation ((truncation 2).map f) := by
  rw [← truncEquiv_apply]
  rfl

theorem decode_comp (f : X ⟶ Y) (g : Y ⟶ nerve E) :
    decode (f ≫ g) = mapHomotopyCategory f ⋙ decode g := by
  rw [decode_eq,decode_eq,Functor.map_comp,descOfTruncation_comp]
  rfl

def decodeIso {f g : X ⟶ nerve E} (h : SimplicialHo.Related f g) :
    decode f ≅ decode g :=
  eqToIso (congrArg decode (Category.comp_id f).symm) ≪≫
    eqToIso (decode_comp f (𝟙 _)) ≪≫ Functor.isoWhiskerRight h.iso.some (decode (𝟙 _)) ≪≫
    eqToIso (decode_comp g (𝟙 _)).symm ≪≫ eqToIso (congrArg decode (Category.comp_id g))

def ofRelated {F G : X.HomotopyCategory ⥤ E}
    (h : SimplicialHo.Related (codes X E F) (codes X E G)) : F ≅ G :=
  eqToIso ((codes X E).symm_apply_apply F).symm ≪≫ decodeIso h ≪≫
    eqToIso ((codes X E).symm_apply_apply G)

end
end WeakUnits.Geometry.NerveCodes
