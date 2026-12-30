module
public import Geometry.CompletedEnrichedHoms

@[expose] public section

/-! # Naturality for the actual cylinder completions on both sides of the hom formula -/
namespace WeakUnits.Geometry.Sites.MarkedCompletion.Enriched
open CategoryTheory Opposite Limits
open scoped Simplicial
open Theta Theta.Site Theta.Positive
open Cells Cells.Native
open Enrichment.Reconstruction (built onFunctor Comparison)
open GlobularCylinder (weakUnits marked)
noncomputable section
variable {n : ℕ} {A B : Enrichment.Category n}
variable (F : Enrichment.Functor A B)

theorem lower_compatible (x y : A.O) :
    (readMap (lowerMap F x y)).thenMap
      (readMap (iso (weakUnits (B.hom (F.obj x) (F.obj y)))).hom) =
    (readMap (iso (weakUnits (A.hom x y))).hom).thenMap (F.arr x y).send :=
  congrArg readMap (natural (marked (F.arr x y)))

theorem precompose {C : Theta.Cat} {P Q R S T U : Pre C}
    (a : Transform P Q) (b : Transform R S) (u : Transform P R) (v : Transform Q S)
    (p : Transform Q T) (q : Transform S U) (w : Transform T U) (t : C.Obj)
    (e : u.thenMap b = a.thenMap v)
    (h : Pasting.Homotopic ((p.val t).thenMap (w.val t)) ((v.val t).thenMap (q.val t))) :
    Pasting.Homotopic (((a.thenMap p).val t).thenMap (w.val t))
      ((u.val t).thenMap ((b.thenMap q).val t)) :=
  (h.pre (a.val t)).trans
    (Pasting.Homotopic.of_eq (congrArg (fun z => (Transform.val z t).thenMap (q.val t)) e.symm))

theorem hom_natural (x y : A.O) (t : (theta n).Obj) :
    Pasting.Homotopic
      (((homComparison A x y).val t).thenMap ((fibreMap F x y).val t))
      (((readMap (lowerMap F x y)).val t).thenMap ((homComparison B (F.obj x) (F.obj y)).val t)) :=
  precompose (readMap (iso (weakUnits (A.hom x y))).hom)
    (readMap (iso (weakUnits (B.hom (F.obj x) (F.obj y)))).hom)
    (readMap (lowerMap F x y)) (F.arr x y).send
    ((evaluation A).compare x y) ((evaluation B).compare (F.obj x) (F.obj y))
    (fibreMap F x y) t (lower_compatible F x y)
    (Comparison.hom_natural (evaluation A) (evaluation B) F _ (compatible F) x y t)

theorem criterion : pointwise (theta (n+1)) (realize F) ↔ F.DK :=
  (GlobularCylinder.criterion (onFunctor F)).trans (Enrichment.Reconstruction.detects F)

end
end WeakUnits.Geometry.Sites.MarkedCompletion.Enriched
