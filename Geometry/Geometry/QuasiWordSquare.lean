module
public import Geometry.QuasiHomSets
public import Geometry.LocalizerComparison

@[expose] public section

/-! # The natural square from ordinary localization to the horizontal homotopy category -/

namespace WeakUnits.Geometry.Localization
open CategoryTheory Opposite Categories Bisimplicial
open scoped Simplicial
noncomputable section
open Ordinary (Relative RelFun)
variable {C D E : Relative.{1,0}} {m n k : ℕ}
open Rezk.Kan hiding pre post
variable [(weak C).IsMultiplicative] [(weak D).IsMultiplicative]
variable {F : RelFun C D} {G : RelFun D C}

open SegalFibre (Detected detect)
open Tamsamani
open Bisimplicial.Ho (action arrow obj arrows)

open scoped WeakUnits.Geometry.Strings WeakUnits.Geometry.Sites WeakUnits.Geometry.Multi
open SimplicialHo (Inverses Categorical)
open Underlying (byMap parameter)

open SSet.HomotopyCategory (homMk)

theorem heq_arrow {K : SSet.{1}} {x y x' y' : K _⦋0⦌}
    {e : K.Edge x y} {r : K.Edge x' y'} (p : e.edge = r.edge) :
    HEq (homMk e) (homMk r) := by
  have a := e.src_eq.symm.trans ((congrArg (K.δ 1) p).trans r.src_eq)
  have b := e.tgt_eq.symm.trans ((congrArg (K.δ 0) p).trans r.tgt_eq)
  subst x' y'
  exact heq_of_eq (congrArg homMk (SSet.Edge.ext p))

theorem intoHo_natural (F : RelFun C D) :
    intoHo C ⋙ SSet.mapHomotopyCategory (inducedQuasi F) =
      (localizer F).functor ⋙ intoHo D := by
  refine Functor.hext (fun x => quasiImage_map F x.val) ?_
  intro x y f
  let t := (CategoryTheory.nerve.edgeMk f).map (quasiUnit C)
  refine HEq.trans (heq_of_eq (SSet.mapHomotopyCategory_map_homMk (inducedQuasi F) t))
    (heq_arrow (r := (CategoryTheory.nerve.edgeMk ((localizer F).functor.map f)).map
      (quasiUnit D)) ?_)
  have p := ConcreteCategory.congr_hom
    (NatTrans.congr_app (quasiUnit_natural F) (op ⦋1⦌)) (ComposableArrows.mk₁ f)
  exact p.trans (congrArg ((quasiUnit D).app (op ⦋1⦌))
    (CategoryTheory.nerveMap_app_mk₁ (localizer F).functor f))

theorem word_natural (F : RelFun C D) :
    fromWords C ⋙ SSet.mapHomotopyCategory (inducedQuasi F) =
      Categories.functor F.induced ⋙ fromWords D := by
  apply Categories.cancel
  rw [← Functor.assoc,unit_word,← Functor.assoc,← Categories.square,
    Functor.assoc,unit_word,intoHo_natural]

end
end WeakUnits.Geometry.Localization
