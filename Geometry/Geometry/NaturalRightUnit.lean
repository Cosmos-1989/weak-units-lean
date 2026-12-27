module
public import Geometry.MathlibRightUnit
public import Geometry.StandardEquivalences

@[expose] public section

/-! # Naturality in the diagram and invariance of the derived right extension -/

namespace WeakUnits.Geometry
open CategoryTheory Opposite
open scoped Simplicial

noncomputable section

open Theta Theta.Positive
namespace Sites
variable {C : Theta.Cat} {W : Wide C} {P Q : Positive.Space W}

variable {D : Theta.Cat} {V : Wide D}

namespace Right
open Ran
variable (L : Index V W) (Y : Positive.Space V)

def resolution (W : Wide C) : PositiveDiagram W ⥤ PositiveDiagram W where
  obj F := positive (replace (readPositive F))
  map a := positiveMap (Ran.map (identical W) (readPositiveMap a))
  map_id _ := NatTrans.ext (funext fun _ =>
    SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun _ => rfl)
  map_comp _ _ := NatTrans.ext (funext fun _ =>
    SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun _ => rfl)

def inclusionMap (W : Wide C) : 𝟭 (PositiveDiagram W) ⟶ resolution W where
  app F := positiveSource F _ (eta (readPositive F))
  naturality F G a := by
    have e := unit_natural (identical W) (readPositiveMap a)
    exact NatTrans.ext (funext fun i => SSet.hom_ext fun j =>
      ConcreteCategory.hom_ext _ _ fun s =>
        congrArg (fun b : Mor (readPositive F) (replace (readPositive G)) =>
          (b.val i.unop).app (m := j.unop.len) s) e.symm)

theorem inclusion_mono (F : PositiveDiagram W) : Mono ((inclusionMap W).app F) := by
  apply (NatTrans.mono_iff_mono_app _).mpr
  intro i
  apply (NatTrans.mono_iff_mono_app _).mpr
  intro j
  exact (mono_iff_injective _).mpr (eta_mono (readPositive F) i.unop j.unop.len)

theorem inclusion_weak (F : PositiveDiagram W) :
    Extension.objectwise ((inclusionMap W).app F) :=
  fun i {_} k => Pasting.KanTest.of_equiv (unit_id (readPositive F) i.unop) k

abbrev restrictDiagram (L : Index V W) : PositiveDiagram W ⥤ PositiveDiagram V :=
  (Functor.whiskeringLeft _ _ _).obj (index L).op

def rightDerived : PositiveDiagram W ⥤ PositiveDiagram W :=
  restrictDiagram L ⋙ resolution V ⋙ standard L

def naturalUnit : 𝟭 (PositiveDiagram W) ⟶ rightDerived L where
  app := derived L
  naturality F G a := by
    let b := (restrictDiagram L).map a
    let f := (resolution V).map b
    let e := counit L (replace ((readPositive F).pull L))
    let e' := counit L (replace ((readPositive G).pull L))
    change a ≫ derived L G = derived L F ≫ (standard L).map f
    apply Functor.hom_ext_of_isRightKanExtension _ e'
    have h : (index L).op.whiskerLeft ((standard L).map f) ≫ e' = e ≫ f :=
      ((index L).op.ranCounit (H := SSet.{0})).naturality f
    erw [Functor.whiskerLeft_comp,Functor.whiskerLeft_comp,Category.assoc,Category.assoc,h,
      ← Category.assoc _ e,derived_fac,derived_fac]
    exact (inclusionMap V).naturality b

theorem arbitrary_weak {F G : PositiveDiagram V} (a : F ⟶ G)
    (h : Extension.objectwise a) : Extension.objectwise ((resolution V).map a) := by
  intro i K k
  have e := NatTrans.congr_app ((inclusionMap V).naturality a) i
  have d := congrArg extract e
  change extract (a.app i ≫ ((inclusionMap V).app G).app i) =
    extract (((inclusionMap V).app F).app i ≫ ((resolution V).map a).app i) at d
  rw [extract_comp,extract_comp] at d
  refine Pasting.KanTest.cancel_left (inclusion_weak F i) ?_ k
  rw [← d]
  exact fun {_} t => Pasting.KanTest.comp (h i) (inclusion_weak G i) t

end Right

end Sites

end
end WeakUnits.Geometry
