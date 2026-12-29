module
public import Geometry.MovingEdgeEquivalence
public import Geometry.ActualSiteParameters
public import Geometry.MappingYoneda
public import WeakUnits.SiteHomotopyEndpoints

@[expose] public section

/-! # Natural transformations between the ordinary diagrams for every parameter -/

namespace WeakUnits.Geometry.Sites
open CategoryTheory Opposite
open scoped Simplicial
noncomputable section
open Theta Theta.Site Theta.Positive
namespace Prescribed
open SSet MonoidalCategory Joyal.Prism
open Diagrams.Families (tensorValue)
open Diagrams.Families renaming tensorMap → paramMap
open Theta.Indexed.Parameters
variable {C : Theta.Cat} {W : Wide C}
    {K L : SSet.{0}} {U V : Pasting.Simp}

variable {X : SetPre (Augmented.cat W)} {A B : Part X} {R : Pre (Augmented.cat W)}
open Inert (domain includePart)

abbrev target (R : Pre (Augmented.cat W)) := positive (Augmented.forget R)

def display (h : Concrete.NoExtra A) (R : Pre (Augmented.cat W)) (K : SSet.{0}) :
    (K ⟶ diagram (Site.space A R)) ≃ (tensorValue (domain A) K ⟶ target R) :=
  (Iso.homCongr (Iso.refl K) (Cylinders.asIso (Concrete.discard h R))).trans
    (Inert.represent h (target R) K)

def vertices (h : Concrete.NoExtra A) (R : Pre (Augmented.cat W)) :
    (Site.space A R).obj 0 ≃ (domain A ⟶ target R) :=
  (show (Site.space A R).obj 0 ≃ Mor (Concrete.actual A) (Augmented.forget R) from
    ⟨Concrete.fromVertex,Concrete.asVertex h,Concrete.as_from h,Concrete.from_as h⟩).trans
      (positiveHom (domain A) (target R))

theorem change (h : Concrete.NoExtra A) (f : K ⟶ diagram (Site.space A R)) (u : L ⟶ K) :
    display h R L (u ≫ f) = paramMap (𝟙 (domain A)) u ≫ display h R K f :=
  rfl

theorem along (h : Concrete.NoExtra A) (k : Concrete.NoExtra B) (i : Below A B)
    (f : K ⟶ diagram (Site.space B R)) :
    display h R K (f ≫ arrow (select R i)) =
      paramMap (includePart i) (𝟙 K) ≫ display k R K f :=
  rfl

theorem along_vertex (h : Concrete.NoExtra A) (k : Concrete.NoExtra B) (i : Below A B)
    (p : (Site.space B R).obj 0) :
    vertices h R ((select R i).app p) = includePart i ≫ vertices k R p :=
  rfl

end Prescribed
end
end WeakUnits.Geometry.Sites
