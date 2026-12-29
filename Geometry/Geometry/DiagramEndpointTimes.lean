module
public import Geometry.DiagramPrismIso

@[expose] public section

/-! # Reading the two endpoints and the given restriction as equalities of diagrams -/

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

open Pasting.Arc (atEnd)

def insertTime (T : J ⥤ PositiveDiagram W) (j : Fin 2) : T ⟶ tensorDiagram T Δ[1] where
  app _ := {
    app := fun _ => {
      app := fun _ => ↾fun x => (x,Small.encode (Pasting.Cylinder.const j _))
      naturality := fun _ _ _ => rfl }
    naturality := fun _ _ _ => rfl }
  naturality _ _ _ := rfl

def tracks (hm : EmptyAt (discreteData M)) (T : J ⥤ PositiveDiagram W) :
    (Mapping M T) _⦋1⦌ ≃ (tensorDiagram (nerve M) Δ[1] ⟶ T) :=
  SSet.yonedaEquiv.symm.trans (representProduct hm T Δ[1])

theorem time (j : Fin 2) :
    insertTime (nerve M) j ≫ homotopy hm g =
      endpoint hm (atEnd (X := Theta.Indexed.maps M (extend T)) g j) := by
  apply NatTrans.ext
  funext a
  apply NatTrans.ext
  funext t
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  intro s
  exact (Pasting.Arc.pull_end (X := ((extend T).obj a).obj (some t.unop))
    ((g.val a).app (x := some t.unop) s) j d.unop.len).symm

theorem along_edge (q : (Mapping N T) _⦋1⦌) :
    external (along p) (𝟙 Δ[1]) ≫ homotopy hn q =
      homotopy hm ((restrictTo p T).app _ q) := by
  unfold homotopy
  rw [← changeSource hm hn p,SSet.yonedaEquiv_symm_comp]

theorem along_end (j : Fin 2) :
    along p ≫ endpoint hn (e j) = endpoint hm ((restrictTo p T).app _ (e j)) := by
  apply NatTrans.ext
  funext a
  apply NatTrans.ext
  funext t
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  intro s
  rfl

end Families
end
end WeakUnits.Geometry.Sites.Diagrams
