module
public import Geometry.NaturalParameterProduct

@[expose] public section

/-! # Reindexing a represented family in the diagram and the parameter -/

namespace WeakUnits.Geometry.Sites.Diagrams
open CategoryTheory Opposite
open scoped Simplicial
noncomputable section
open Theta Theta.Site Theta.Positive
open Theta.Indexed (Target Change Source SourceMap opposite)
variable {J : Type} [Category.{0} J] {I : Theta.Cat}
namespace Families
open Theta.Indexed.Parameters
variable {W : Wide I} {M N : Source (Index J) (Augmented.cat W)}
    {T U : J ⥤ PositiveDiagram W} {K L : SSet.{0}}

def external (p : T ⟶ U) (f : K ⟶ L) : tensorDiagram T K ⟶ tensorDiagram U L where
  app a := tensorMap (p.app a) f
  naturality := by
    intro a b i
    change tensorMap (T.map i ≫ p.app b) f = tensorMap (p.app a ≫ U.map i) f
    rw [p.naturality i]

def along (p : SourceMap M N) : nerve M ⟶ nerve N :=
  restrictMap {
    val := fun a => (p.val a).const
    natural := fun i s => p.natural i s }

theorem changeParameter (h : EmptyAt (discreteData M)) (f : K ⟶ Mapping M T) (u : L ⟶ K) :
    representProduct h T L (u ≫ f) =
      external (𝟙 (nerve M)) u ≫ representProduct h T K f := rfl

theorem changeSource (h : EmptyAt (discreteData M)) (k : EmptyAt (discreteData N))
    (p : SourceMap M N) (f : K ⟶ Mapping N T) :
    representProduct h T K (f ≫ restrictTo p T) =
      external (along p) (𝟙 K) ≫ representProduct k T K f := rfl

end Families
end
end WeakUnits.Geometry.Sites.Diagrams
