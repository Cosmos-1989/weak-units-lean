module
public import Geometry.PositiveSiteLifting
public import Geometry.NaturalParameterProduct

@[expose] public section

/-! # Mapping from a subpresheaf as natural transformations with a simplicial parameter -/

namespace WeakUnits.Geometry.Sites
open CategoryTheory Opposite
open scoped Simplicial
noncomputable section
open Theta Theta.Site Theta.Positive
namespace Inert
variable {C : Theta.Cat} {W : Wide C} {d : ℕ}
open Pasting (KanObject HEquiv)
open Diagrams.Families (tensorValue tensorMap)
variable {X : SetPre (Augmented.cat W)} {A B : Part X}
    {F G : PositiveDiagram W} {K L : SSet.{0}}

abbrev domain (A : Part X) : PositiveDiagram W := positive (Concrete.actual A)

def includePart (i : Below A B) : domain A ⟶ domain B :=
  positiveMap (Augmented.forgetMap (Entire.Core.partMap i))

theorem inclusion_monic (i : Below A B) : Mono (includePart i) := by
  apply (NatTrans.mono_iff_mono_app _).mpr
  intro x
  apply (NatTrans.mono_iff_mono_app _).mpr
  intro k
  exact (mono_iff_injective _).mpr
    (Entire.Core.mono i (some x.unop) k.unop.len)

abbrev Mapping (A : Part X) (F : PositiveDiagram W) :=
  diagram (Concrete.complex A (readPositive F))

def restrictTo (i : Below A B) (F : PositiveDiagram W) : Mapping B F ⟶ Mapping A F :=
  arrow (select (Augmented.presheaf (readPositive F)) i)

def represent (h : Concrete.NoExtra A) (F : PositiveDiagram W) (K : SSet.{0}) :
    (K ⟶ Mapping A F) ≃ (tensorValue (domain A) K ⟶ F) :=
  ((Small.maps K (Mapping A F)).symm.trans
    (show Pasting.Map (fromSet K) (Concrete.complex A (readPositive F)) ≃
       Mor ((Concrete.actual A).tensor (fromSet K)) (readPositive F)
      from ⟨Concrete.evaluate,Concrete.abstractMap h,Concrete.beta h,Concrete.eta h⟩)).trans
    (positiveHom (tensorValue (domain A) K) F)

theorem changeParam (h : Concrete.NoExtra A) (u : K ⟶ Mapping A F) (v : L ⟶ K) :
    represent h F L (v ≫ u) = tensorMap (𝟙 (domain A)) v ≫ represent h F K u :=
  rfl

theorem changeDomain (h : Concrete.NoExtra A) (k : Concrete.NoExtra B)
    (i : Below A B) (u : K ⟶ Mapping B F) :
    represent h F K (u ≫ restrictTo i F) =
      tensorMap (includePart i) (𝟙 K) ≫ represent k F K u := rfl

end Inert
end
end WeakUnits.Geometry.Sites
