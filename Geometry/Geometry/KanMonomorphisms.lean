module
public import Geometry.PositiveKan
public import Mathlib.CategoryTheory.Functor.KanExtension.Adjunction

@[expose] public section

/-! # Monomorphisms under positive left Kan extension -/

namespace WeakUnits.Geometry
open CategoryTheory Opposite
open scoped Simplicial

noncomputable section

open Theta Theta.Positive
namespace Sites
variable {C : Theta.Cat} {W : Wide C} {P Q : Positive.Space W}

namespace Extension
variable (R : Forms W) (F : PositiveDiagram W)

def pointwise :
    (Functor.LeftExtension.mk (extend R F) (unit R F)).IsPointwiseLeftKanExtension :=
  letI := isLeftKanExtension R F
  Functor.isPointwiseLeftKanExtensionOfIsLeftKanExtension _ _

abbrev standard (W : Wide C) : PositiveDiagram W ⥤ Full C :=
  Functor.lan (H := SSet.{0}) (inclusion W).op

abbrev standardUnit (F : PositiveDiagram W) :
    F ⟶ (inclusion W).op ⋙ (standard W).obj F :=
  ((inclusion W).op.lanUnit (H := SSet.{0})).app F

def canonical : extend R F ≅ (standard W).obj F :=
  letI := isLeftKanExtension R F
  Functor.leftKanExtensionUnique _ (unit R F) _ (standardUnit F)

theorem canonical_fac :
    unit R F ≫ (inclusion W).op.whiskerLeft (canonical R F).hom = standardUnit F := by
  have := isLeftKanExtension R F
  unfold canonical
  rw [Functor.leftKanExtensionUnique_hom,Functor.descOfIsLeftKanExtension_fac]

variable {F} {G : PositiveDiagram W}

def induced (a : F ⟶ G) : extend R F ⟶ extend R G :=
  transform (R.map (readPositiveMap a))

theorem induced_mono (a : F ⟶ G) [Mono a] : Mono (induced R a) := by
  have mono : ∀ x n, Function.Injective (@((readPositiveMap a).val x).app n) := by
    intro x n
    have m := (NatTrans.mono_iff_mono_app a).mp inferInstance (op x)
    exact (mono_iff_injective _).mp
      ((NatTrans.mono_iff_mono_app _).mp m (op ⦋n⦌))
  apply (NatTrans.mono_iff_mono_app _).mpr
  intro i
  apply (NatTrans.mono_iff_mono_app _).mpr
  intro j
  exact (mono_iff_injective _).mpr (R.mono _ mono i.unop j.unop.len)

theorem induced_unit (a : F ⟶ G) :
    unit R F ≫ (inclusion W).op.whiskerLeft (induced R a) = a ≫ unit R G := by
  have e := R.back_extend ((readPositiveMap a).seq (R.eta (readPositive G)))
  apply NatTrans.ext
  funext i
  apply SSet.hom_ext
  intro j
  exact ConcreteCategory.hom_ext _ _ fun t =>
    congrArg (fun b : Mor (readPositive F) (restrict W (R.lan (readPositive G))) =>
      (b.val i.unop).app (m := j.unop.len) t) e

theorem canonical_naturality (a : F ⟶ G) :
    (canonical R F).hom ≫ (standard W).map a = induced R a ≫ (canonical R G).hom := by
  have := isLeftKanExtension R F
  apply Functor.hom_ext_of_isLeftKanExtension _ (unit R F)
  rw [Functor.whiskerLeft_comp,Functor.whiskerLeft_comp,← Category.assoc,
    canonical_fac,← Category.assoc,induced_unit,Category.assoc,canonical_fac]
  exact (((inclusion W).op.lanUnit (H := SSet.{0})).naturality a).symm

include R in
theorem preserves : (standard W).PreservesMonomorphisms := by
  constructor
  intro F G a ha
  have := induced_mono R a
  have eq : (standard W).map a =
      (canonical R F).inv ≫ induced R a ≫ (canonical R G).hom := by
    rw [← canonical_naturality,Iso.inv_hom_id_assoc]
  rw [eq]
  infer_instance

end Extension

end Sites

end
end WeakUnits.Geometry
