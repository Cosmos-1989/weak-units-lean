module
public import WeakUnits.WhiskeringCriterion

@[expose] public section

/-! # The intrinsic test for a two-dimensional strict object -/
namespace WeakUnits.Cells
open Theta Theta.Site Theta.Strings Theta.Collapse.Wreath Fibres
variable {B C : Type} {n d : Nat} {S : Signature B d} {T : Signature C d}
    {f : FaceMap S T} {a : B}
noncomputable section

open Theta.Positive Family
namespace Native

open Outer (CompleteSegal ob)
open Outer.Action (hom atPair)
open Disks (globes)
open Realization (insert realize send marked Pointwise)
namespace Labels
variable {A : Layer S} {N : System A.next (site n)}
    {h : d < 4} {e : A.Ends}
    {R H : (theta n).Obj}

namespace Arrays
open Rect (block uniform)
open Rect.Prolong
open Rect.Prolong.Tables (Names Face sub MarkedTable links flags)
open Unital.Ordinal (atVertex)
open Unital.Extension.Pin (unitStep)
open Row (ord)
variable {g l m : Nat} {r s t : (theta n).Obj}
  {x y z : A.X a}

open Rect.Prolong.Tables (ProductCompatible)
open Assembly (stable)

open Theta.Positive.Selector

namespace AtOne
open PointModel OneMap
variable {L : Layer A.next} {K : Layer L.next} {j : d+1 < 4}
  {F : FamilyOf (n := 2) (extend h (extend j (Native.constant K (site 0))))}
  {k : ProductCompatible (down (down F))}
  (u : LayerTest (n := 0) (down F) k) (w : Closed h (down F) a)
  (p : Cells.Hom L x x)


def Algebraic (h : d < 4) (j : d+1 < 4) (p : Cells.Hom L x x) (e : Cells.Hom K p p) : Prop :=
  Adjacent K ⟨d+1,j⟩ rfl (fun _ => Eq) (bd x x) (Cells.times L ⟨d,h⟩ rfl p p) p ∧
  (∀ y : A.X a, DK (L := K) (K := K) j (leftObj (h := h) (y := y) p) (leftArr (h := h) e)) ∧
  ∀ y : A.X a, DK (L := K) (K := K) j (rightObj (h := h) (y := y) p) (rightArr (h := h) e)

include u in
theorem idem :
    ClassOf (down F) (bd x x)
      (mul (n := 1) (x := x) (y := x) (z := x) (N := extend j (Native.constant K (site 0))) h (OneMap.node K p) (OneMap.node K p))
      (OneMap.node K p) ↔
    Adjacent K ⟨d+1,j⟩ rfl (fun _ => Eq) (bd x x) (Cells.times L ⟨d,h⟩ rfl p p) p := by
  have s : mul (n := 1) (x := x) (y := x) (z := x) (N := extend j (Native.constant K (site 0))) h (OneMap.node K p) (OneMap.node K p) =
      OneMap.node K (Cells.times L ⟨d,h⟩ rfl p p) :=
    String.ext (fun _ _ => rfl) (fun i => Fin.elim0 i)
  rw [s,← adjacent_last (down F) u.correct]
  exact Iff.rfl

theorem algebraic :
    WeakAt (U := F) w (OneMap.node K p) ↔ Algebraic h j p (atUnit u p) := by
  have v : Picks F (OneMap.node K p) (pointObj (d := d+1)) (name u p) := one_selected _ _
  refine (intrinsic w u.products good v).trans ?_
  exact and_congr (idem u p)
    (and_congr (forall_congr' (left_test u w p)) (forall_congr' (right_test u w p)))

theorem full_right (e : WeakAt (U := F) w (OneMap.node K p))
    (q t : Cells.Hom L y x) :
    Function.Injective (rightArr (h := h) (atUnit u p) q t) ∧
      Function.Surjective (rightArr (h := h) (atUnit u p) q t) :=
  (((algebraic u w p).mp e).2.2 y).2 q t

theorem full_left (e : WeakAt (U := F) w (OneMap.node K p))
    (q t : Cells.Hom L x y) :
    Function.Injective (leftArr (h := h) (atUnit u p) q t) ∧
      Function.Surjective (leftArr (h := h) (atUnit u p) q t) :=
  (((algebraic u w p).mp e).2.1 y).2 q t

end AtOne

end Arrays
end Labels
end Native
end
end WeakUnits.Cells
