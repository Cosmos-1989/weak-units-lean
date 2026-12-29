module
public import Geometry.FixedTupleTransport

@[expose] public section

/-! # Comparison of strict and derived fibres when the object labels agree up to paths -/
namespace WeakUnits.Geometry.Sites.InnerTuples
open CategoryTheory Opposite Limits HomotopicalAlgebra
open scoped Simplicial
noncomputable section
open Theta Theta.Site Theta.Positive Theta.Positive.Rect
open Presented (fibrantDiagrams)
variable {I : Theta.Cat}
namespace ObjectPaths
open Prolong.Full.InnerIndex (lane)
open Pasting.Arc (atEnd)
variable {m : ℕ} (Y : Full (delta I)) (a b : Tuple.Points (read Y) m)

variable {U V : Full (delta I)} (p : U ⟶ V)
    (s : Tuple.Points (read U) m) (t : Tuple.Points (read V) m)

abbrev unitMap (U : Full (delta I)) (s : Tuple.Points (read U) m) :
    fibre U s ⟶ resolvedFibre U s := Index.component (Index.atTuple U s)

theorem change (h : Fibrant U) (k : Fibrant V)
    (w : pointwise I (Index.transport p m)) (w₀ : pointwise I (Index.transport p 0))
    (e : ∀ j, (objects V).cls (Tuple.send (readMap p) s j) = (objects V).cls (t j)) :
    ∃ (q : fibre U s ⟶ fibre V t) (r : resolvedFibre U s ⟶ resolvedFibre V t),
      pointwise I q ∧ (∃ i, Inverse q i) ∧ pointwise I r ∧ (∃ j, Inverse r j) ∧
      component (q ≫ includeFibre V t) = component (includeFibre U s ≫ Index.transport p m) ∧
      component (unitMap U s ≫ r) = component (q ≫ unitMap V t) := by
  let := Recognition.model (fibrantDiagrams I)
  let u := Tuple.send (readMap p) s
  let f := Index.along p (show Tuple.send (readMap p) s = u from rfl)
  let x := Index.onFibre f
  have wx : pointwise I x := (Index.two_rows p _ h k w w₀).1
  obtain ⟨y,wy,_,proj⟩ := equivalent V u t k e
  have w₁ := Transport.weak.mpr wx
  have w₂ := Transport.weak.mpr wy
  have wq : pointwise I (x ≫ y) := Transport.weak.mp (by infer_instance)
  have iq := (pointwise_iff_inverse (fixed_fibrant U s h) (fixed_fibrant V t k) _).mp wq
  obtain ⟨r,wr,ir,d⟩ := transfer (u := unitMap U s) (v := unitMap V t)
    (Index.comparison_weak (Index.atTuple U s) h).2
    (Index.comparison_weak (Index.atTuple V t) k).2 iq
  refine ⟨x ≫ y,r,wq,iq,wr,ir,?_,d⟩
  have c : Index.onRow f = Index.transport p m := by
    change Index.restrict U (Pasting.Arrow.ident m) ≫ Index.transport p m = _
    rw [Index.restrict_id,Category.id_comp]
  have g : x ≫ includeFibre V u = includeFibre U s ≫ Index.transport p m :=
    (Index.onFibre_forget f).trans (congrArg (includeFibre U s ≫ ·) c)
  rw [Category.assoc,← g]
  exact congrArg (SSet.mapπ₀ (pre x _)) proj

end ObjectPaths
end
end WeakUnits.Geometry.Sites.InnerTuples
