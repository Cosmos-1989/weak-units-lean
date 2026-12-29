module
public import Geometry.TupleBaseCover

@[expose] public section

/-! # All vertices in the object-space cover are represented by the paper's tuples -/
namespace WeakUnits.Geometry.Sites.InnerTuples
open CategoryTheory Opposite Limits HomotopicalAlgebra
open scoped Simplicial
noncomputable section
local instance modelForEveryTupleVertex : ModelCategory SSet.{0} := KanQuillen.model
open Theta Theta.Site Theta.Positive Theta.Positive.Rect
open Prolong.Full.InnerIndex (lane)
open MarkedCompletion
open Presented (fibrantDiagrams)
namespace Detection
variable {I : Theta.Cat} {U V : Full (delta I)}
variable (Y : Full (delta I)) (m : ℕ) (a : (Shape I)ᵒᵖ)

variable {m}

theorem joint {K : SSet.{0}} (f g : K ⟶ (vertices Y m).obj a)
    (h : ∀ j, f ≫ (proj Y m j).app a = g ≫ (proj Y m j).app a) : f = g := by
  let t := (Explicit.prodIso (entries Y m)).app a
  have e (j : Fin (m+1)) :
      t.inv ≫ (Explicit.project (entries Y m) j).app a = (proj Y m j).app a := by
    rw [← Explicit.prod_projection]
    exact t.inv_hom_id_assoc _
  apply (cancel_mono t.inv).mp
  apply SSet.hom_ext
  intro n
  apply ConcreteCategory.hom_ext
  intro x
  funext j
  have b : (f ≫ t.inv) ≫ (Explicit.project (entries Y m) j).app a =
      (g ≫ t.inv) ≫ (Explicit.project (entries Y m) j).app a := by
    rw [Category.assoc,e,Category.assoc,e,h]
  exact ConcreteCategory.congr_hom (NatTrans.congr_app b _) x

abbrev labels (x : Δ[0] ⟶ tuples Y m) : Tuple.Points (read Y) m :=
  SSet.yonedaEquiv x

theorem represents (x : Δ[0] ⟶ tuples Y m) :
    (pointIso a).hom ≫ (tuplePoint Y (labels Y x)).app a = x ≫ assemble Y m a := by
  apply joint Y a
  intro j
  have e : (Explicit.prodIso (entries Y m)).hom.app a ≫ (proj Y m j).app a =
      (Explicit.project (entries Y m) j).app a :=
    NatTrans.congr_app (Explicit.prod_projection (entries Y m) j) a
  have d : (tuplePoint Y (labels Y x)).app a ≫ (proj Y m j).app a =
      (constant Y (labels Y x) j).app a := NatTrans.congr_app (coordinate _ _ _) a
  rw [Category.assoc,d,Category.assoc]
  let u := arrow (Prolong.Fixed.labels (Prolong.Full.rows (read Y)) m a.unop)
  have g : assemble Y m a ≫ (proj Y m j).app a =
      u ≫ (Explicit.project (entries Y m) j).app a :=
    (Category.assoc u _ _).trans (congrArg (u ≫ ·) e)
  rw [g]
  apply SSet.yonedaEquiv.injective
  rw [SSet.yonedaEquiv_comp,SSet.yonedaEquiv_comp x]
  exact ((read Y).obj (0,a.unop)).constant_zero (Tuple.entry (read Y) a.unop (labels Y x j))

end Detection
end
end WeakUnits.Geometry.Sites.InnerTuples
