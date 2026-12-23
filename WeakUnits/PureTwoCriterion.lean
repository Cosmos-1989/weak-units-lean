module
public import WeakUnits.PureTwoActions

@[expose] public section

/-! # An intrinsic weak-unit test in ambient dimension three -/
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


namespace AtTwo
open PointModel
variable {L : Layer A.next} {K : Layer L.next} {Y : Layer K.next} {j : d+1 < 4} {l : d+2 < 4}
  {F : FamilyOf (n := 3) (extend h (extend j (extend l (Native.constant Y (site 0)))))}
  {k : ProductCompatible (down (down (down F)))}
  (u : LayerTest (n := 0) (down (down F)) k)
  (v : LayerTest (n := 1) (down F) u.products)
  (w : Closed h (down F) a) (p : Cells.Hom L x x)
  (r : Choice2 j l p Y)

def Algebraic (h : d < 4) (j : d+1 < 4) (l : d+2 < 4) (p : Cells.Hom L x x)
    (r : Choice2 j l p Y) : Prop :=
  Binary.adjacent2 K Y j l (bd x x) (L.op (high h x x x) p p) p ∧
    (∀ y : A.X a, Binary.left2 j l (b := ()) (high h x x y) r.cells) ∧
    ∀ y : A.X a, Binary.right2 j l (b := ()) (high h y x x) r.cells

include u v in
theorem algebraic :
    WeakAt (U := F) w (node Y l p) ↔ Algebraic h j l p r := by
  have e : Picks F (node Y l p) (point₂Obj l) (r.marked u v) := r.picks u v
  refine (intrinsic w v.products (good u v) e).trans ?_
  exact and_congr (idem u v p)
    (and_congr (forall_congr' (left_cells u v w p r)) (forall_congr' (right_cells u v w p r)))

include u v in
theorem intrinsic_cells :
    (WeakAt (U := F) w (node Y l p) ↔ ∃ t : Choice2 j l p Y, Algebraic h j l p t) ∧
    (WeakAt (U := F) w (node Y l p) ↔ ∀ t : Choice2 j l p Y, Algebraic h j l p t) :=
  ⟨⟨fun e => ⟨choose2 u v p,(algebraic u v w p _).mp e⟩,
    fun ⟨t,e⟩ => (algebraic u v w p t).mpr e⟩,
    ⟨fun e t => (algebraic u v w p t).mp e,
      fun e => (algebraic u v w p _).mpr (e (choose2 u v p))⟩⟩

include u v in
theorem full_right (e : WeakAt (U := F) w (node Y l p)) (q t : Cells.Hom L y x) :
    Binary.right1 l (b := bd (a := ()) (A := PointModel.vertex (d+1)) () ())
      (low (high h y x x) q t p p) r.cells :=
  (((algebraic u v w p r).mp e).2.2 y).2 q t () ()

include u v in
theorem full_left (e : WeakAt (U := F) w (node Y l p)) (q t : Cells.Hom L x y) :
    Binary.left1 l (b := bd (a := ()) (A := PointModel.vertex (d+1)) () ())
      (low (high h x x y) p p q t) r.cells :=
  (((algebraic u v w p r).mp e).2.1 y).2 () () q t

end AtTwo

end Arrays
end Labels
end Native
end
end WeakUnits.Cells
