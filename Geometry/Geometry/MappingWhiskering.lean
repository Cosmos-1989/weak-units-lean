module
public import Geometry.SourceCompositions
public import WeakUnits.LocalizedWhiskering

@[expose] public section

/-! # Naturality of the mapping comparison with respect to ordinary source and target maps -/

namespace WeakUnits.Geometry.Sites.Presented
open CategoryTheory Opposite
open scoped Simplicial
noncomputable section
open Theta Theta.Site Theta.Positive
open Rezk.Kan
open WeakUnits.Geometry.Localization (HomSpace)
open WeakUnits.Geometry.Localization.Enrichment (presents)
open WeakUnits.Geometry.Bisimplicial.SegalFibre (Detected)
open scoped WeakUnits.Geometry.Sites
open TupleFrame (enter leave)
variable {I : Theta.Cat} (P : Presented I) {X Y : (Sites.models P.models).Obj}

open scoped WeakUnits.Geometry.Sites.Presented
open Rezk.Kan.Enriched
variable {Z : (Sites.models P.models).Obj}

open Ordinary (Relative RelFun)
open WeakUnits.Geometry.Localization renaming identities → idsOf
variable {C : Relative.{1,0}} [(Categories.weak C).IsMultiplicative]
    (F : RelFun C (Sites.models P.models)) {x y z : C.Obj}

theorem pull_before (f : C.Hom x y) (z : C.Obj) :
    Homotopic ((MG.before (idsOf C) f z).comp (P.pullToModels F x z))
      ((P.pullToModels F y z).comp (Basis.asHom ((readMap (F.map f).hom).into (read (F.obj z).obj)))) := by
  have h := (P.product_return F x y z).pre (MG.putLeft (idsOf C) f z)
  refine h.trans ?_
  have q : (MG.putLeft (idsOf C) f z).comp
      ((prodMap (P.pullToModels F x y) (P.pullToModels F y z)).comp
        (P.productMap (F.obj x) (F.obj y) (F.obj z))) =
      (P.pullToModels F y z).comp (Basis.asHom ((readMap (F.map f).hom).into (read (F.obj z).obj))) := by
    apply Tamsamani.Hom.ext
    intro p k t
    exact congrArg (fun u => (P.productMap (F.obj x) (F.obj y) (F.obj z)).app
      (p := ()) (k := k) (u,(P.pullToModels F y z).app t)) (P.pull_point F f k)
  exact q ▸ Homotopic.refl _

theorem pull_after (x : C.Obj) (g : C.Hom y z) :
    Homotopic ((MG.after (idsOf C) x g).comp (P.pullToModels F x z))
      ((P.pullToModels F x y).comp (Basis.asHom ((readMap (F.map g).hom).out (read (F.obj x).obj)))) := by
  have h := (P.product_return F x y z).pre (MG.putRight (idsOf C) x g)
  refine h.trans ?_
  have q : (MG.putRight (idsOf C) x g).comp
      ((prodMap (P.pullToModels F x y) (P.pullToModels F y z)).comp
        (P.productMap (F.obj x) (F.obj y) (F.obj z))) =
      (P.pullToModels F x y).comp (Basis.asHom ((readMap (F.map g).hom).out (read (F.obj x).obj))) := by
    apply Tamsamani.Hom.ext
    intro p k t
    exact congrArg (fun u => (P.productMap (F.obj x) (F.obj y) (F.obj z)).app
      (p := ()) (k := k) ((P.pullToModels F x y).app t,u)) (P.pull_point F g k)
  exact q ▸ Homotopic.refl _

end
end WeakUnits.Geometry.Sites.Presented
