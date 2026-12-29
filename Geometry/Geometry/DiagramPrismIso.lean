module
public import Geometry.DiagramPrismComplex
public import Geometry.RelativePaths

@[expose] public section

/-! # The entire path fibre is the simplicial set of homotopies of diagrams -/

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
open SSet MonoidalCategory Joyal.Prism
variable {X Y : Pasting.Simp} {n : ℕ}
variable (hm : EmptyAt (discreteData M)) (hn : EmptyAt (discreteData N))
    (p : SourceMap M N) (e : Fin 2 → (Mapping N T) _⦋0⦌) (g : (Mapping M T) _⦋1⦌)

def identifyIso : diagram (strict p T e g) ≅
    extensionSpace (along p) (fun j => endpoint hn (e j)) (homotopy hm g) :=
  NatIso.ofComponents (fun a => (identify hm hn p e g a.unop.len).toIso) (by
    intro a b d
    apply ConcreteCategory.hom_ext
    intro q
    apply Subtype.ext
    apply NatTrans.ext
    funext x
    apply NatTrans.ext
    funext t
    apply SSet.hom_ext
    intro k
    apply ConcreteCategory.hom_ext
    intro y
    rfl)

def solutionHomeo : Geometry.space (strict p T e g) ≃ₜ
    toTop.obj (extensionSpace (along p) (fun j => endpoint hn (e j)) (homotopy hm g)) :=
  TopCat.homeoOfIso (toTop.mapIso (identifyIso hm hn p e g))

theorem contractible
    (h : ContractibleSpace (Geometry.space (strict p T e g))) :
    ContractibleSpace (toTop.obj
      (extensionSpace (along p) (fun j => endpoint hn (e j)) (homotopy hm g))) :=
  (solutionHomeo hm hn p e g).symm.contractibleSpace

end Families
end
end WeakUnits.Geometry.Sites.Diagrams
