module
public import Geometry.PureDiagramArrows
public import Geometry.SmallFamilies
public import WeakUnits.ParameterizedExtensions

@[expose] public section

/-! # Natural transformation complexes on the unaugmented site with arbitrary parameters -/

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

abbrev nerve (M : Source (Index J) (Augmented.cat W)) :=
  restrictIndex (discreteData M)

abbrev params (M : Source (Index J) (Augmented.cat W)) (K : SSet.{0}) :=
  restrictIndex (Theta.Indexed.Parameters.tensor M (fromSet K))

abbrev Mapping (M : Source (Index J) (Augmented.cat W)) (T : J ⥤ PositiveDiagram W) :=
  diagram (Theta.Indexed.maps M (extend T))

def vary (M : Source (Index J) (Augmented.cat W)) (f : K ⟶ L) : params M K ⟶ params M L :=
  restrictMap {
    val := fun a => (M.obj a).const.vary (extract f)
    natural := fun _ _ => rfl }

def pre (p : SourceMap M N) (K : SSet.{0}) : params M K ⟶ params N K :=
  restrictMap {
    val := fun a => (p.val a).const.tensor (fromSet K)
    natural := fun i s => Prod.ext (p.natural i s.1) rfl }

def restrictTo (p : SourceMap M N) (T : J ⥤ PositiveDiagram W) :
    Mapping N T ⟶ Mapping M T :=
  arrow (Theta.Indexed.project p (extend T))

def represent (h : EmptyAt (discreteData M)) (T : J ⥤ PositiveDiagram W) (K : SSet.{0}) :
    (K ⟶ Mapping M T) ≃ (params M K ⟶ T) :=
  ((Small.maps K (Mapping M T)).symm.trans
    (show Pasting.Map (fromSet K) (Theta.Indexed.maps M (extend T)) ≃
      Change (Theta.Indexed.Parameters.tensor M (fromSet K)) (extend T)
      from ⟨unpair,pair,pair_unpair,unpair_pair⟩)).trans (viaEmpty (fun a n t => h a n t.1))

theorem parameter (h : EmptyAt (discreteData M)) (f : K ⟶ Mapping M T) (u : L ⟶ K) :
    represent h T L (u ≫ f) = vary M u ≫ represent h T K f := rfl

theorem source (h : EmptyAt (discreteData M)) (k : EmptyAt (discreteData N))
    (p : SourceMap M N) (f : K ⟶ Mapping N T) :
    represent h T K (f ≫ restrictTo p T) = pre p K ≫ represent k T K f := rfl

end Families
end
end WeakUnits.Geometry.Sites.Diagrams
