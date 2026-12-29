module
public import Geometry.TupleInputChange

@[expose] public section

/-! # Strict comparison over a tuple identified by equality -/
namespace WeakUnits.Geometry.Sites.InnerTuples
open CategoryTheory Opposite Limits
open scoped Simplicial
noncomputable section
open Theta Theta.Site Theta.Positive Theta.Positive.Rect
open Prolong.Full.InnerIndex (lane laneMap move move_id move_comp move_natural)
open Theta.Positive.Unital.Ordinal (atVertex)
variable {I : Theta.Cat}
namespace Index
variable {x y z : Index I} {U V : Full (delta I)} {l m n : ℕ}
variable {m : ℕ} {X Y : Full (delta I)} (p : X ⟶ Y)
   {u : Tuple.Points (read X) m} {v : Tuple.Points (read Y) m}
   (e : Tuple.send (readMap p) u = v)

abbrev atTuple (X : Full (delta I)) (u : Tuple.Points (read X) m) : Index I :=
  ⟨X,m,u⟩

def along (p : X ⟶ Y) (e : Tuple.send (readMap p) u = v) : atTuple X u ⟶ atTuple Y v :=
  Map.mk p (Pasting.Arrow.ident m) (fun j => congrFun e j)

theorem along_val (t : I.Obj) (k : ℕ) (a : ((Tuple.fibre (read X) u).obj t).obj k) :
    (((readMap (onFibre (along p e))).val t).app a).val =
      ((readMap p).val (m,t)).app a.val := by
  subst v
  change (((readMap (onFibre (lift (atTuple X u) p))).val t).app a).val = _
  rw [on_input]
  rfl

theorem weak_along (h : Fibrant X) (k : Fibrant Y) (w : pointwise _ p) :
    pointwise I (onFibre (along p e)) ∧ pointwise I (onDerived (along p e)) := by
  subst v
  exact both (atTuple X u) p h k w

end Index
end
end WeakUnits.Geometry.Sites.InnerTuples
