module
public import Geometry.RightProbeAction

@[expose] public section

/-! # Objectwise invariance of ordinary right extension on injective targets -/
namespace WeakUnits.Geometry.Sites.Right
open CategoryTheory Opposite
open scoped Simplicial
open Theta Theta.Positive Theta.Positive.Ran
open Pasting (KanTest)
noncomputable section
variable {C D : Theta.Cat} {W : Wide C} {V : Wide D}
    (L : Index V W) {Y Z : Positive.Space V} {F G : PositiveDiagram V}
theorem probes_weak (a : F ⟶ G) (w : Extension.objectwise a)
    (h : Inert.Injective F) (k : Inert.Injective G) :
    Extension.objectwise (positiveMap (actOnProbes L (readPositiveMap a))) := by
  have h' : Positive.Fibrant (readPositive F) := (Inert.inj_iff F).mp h
  have k' : Positive.Fibrant (readPositive G) := (Inert.inj_iff G).mp k
  have v : (readPositiveMap a).Weak := fun x =>
    KanTest.detect (w (op x)) (Probes.object_kan h' x) (Probes.object_kan k' x)
  intro i K t
  exact KanTest.of_equiv (Mor.out_equiv v h' k' (Strict.probe L i.unop)) t

theorem standard_weak (a : F ⟶ G) (w : Extension.objectwise a)
    (h : Inert.Injective F) (k : Inert.Injective G) :
    Extension.objectwise ((standard L).map a) := by
  have eq : (standard L).map a = (computed L F).inv ≫
      positiveMap (actOnProbes L (readPositiveMap a)) ≫ (computed L G).hom := by
    exact ((computed L F).inv_hom_id_assoc ((standard L).map a)).symm.trans
      (congrArg (fun p => (computed L F).inv ≫ p) (computed_natural L a))
  rw [eq]
  intro i K t
  erw [NatTrans.comp_app,NatTrans.comp_app,extract_comp,extract_comp]
  exact KanTest.comp (Extension.iso_test (((computed L F).app i).symm))
    (KanTest.comp (probes_weak L a w h k i) (Extension.iso_test ((computed L G).app i))) t

end
end WeakUnits.Geometry.Sites.Right
