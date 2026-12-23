module
public import WeakUnits.EndFrameChoice

@[expose] public section

/-! # The intrinsic weak-unit test in ambient dimension four -/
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


namespace AtThree
open PointModel
variable {L : Layer A.next} {K : Layer L.next} {Y : Layer K.next} {Z : Layer Y.next}
    {j : d+1 < 4} {l : d+2 < 4} {o : d+3 < 4}
    {F : FamilyOf (n := 4) (extend h (extend j (extend l (extend o (Native.constant Z (site 0))))))}
    {k : ProductCompatible (down (down (down (down F))))}
    (u : LayerTest (n := 0) (down (down (down F))) k)
    (v : LayerTest (n := 1) (down (down F)) u.products)
    (c : LayerTest (n := 2) (down F) v.products)
    (w : Closed h (down F) a)

include u v c in
theorem intrinsic_cells (p : Cells.Hom L x x) :
    (WeakAt (U := F) w (node Z l o p) ↔ ∃ t : Choice3 j l o p Z, Algebraic h j l o p t) ∧
    (WeakAt (U := F) w (node Z l o p) ↔ ∀ t : Choice3 j l o p Z, Algebraic h j l o p t) :=
  ⟨⟨fun e => ⟨choose3 u v c p,(algebraic u v c w p _).mp e⟩,
    fun ⟨t,e⟩ => (algebraic u v c w p t).mpr e⟩,
    ⟨fun e t => (algebraic u v c w p t).mp e,
      fun e => (algebraic u v c w p _).mpr (e (choose3 u v c p))⟩⟩

variable (p : Cells.Hom (atoms (n := 3) (extend j (extend l (extend o (Native.constant Z (site 0)))))) x x)

def select : Marking.Hom (J₃ j l o ()) (down F (bd x x)) :=
  (choose3 u v c (p.node 0 (Nat.le_refl _))).marked u v c

theorem picks : Picks F p (Choice3.point l o) (select u v c p) :=
  ((choose3 u v c (p.node 0 (Nat.le_refl _))).picks u v c).trans (String.point_empty p)

theorem strict : WeakAt (U := F) w p ↔ StrictTest (U := F) w p (select u v c p) :=
  intrinsic w c.products (good u v c) (picks u v c p)

include u v c in
theorem selectors :
    (WeakAt (U := F) w p ↔ ∃ f : Marking.Hom (J₃ j l o ()) (down F (bd x x)),
      Picks F p (Choice3.point l o) f ∧ StrictTest (U := F) w p f) ∧
    (WeakAt (U := F) w p ↔ ∀ f : Marking.Hom (J₃ j l o ()) (down F (bd x x)),
      Picks F p (Choice3.point l o) f → StrictTest (U := F) w p f) :=
  intrinsic_quantifiers w c.products (good u v c) ⟨select u v c p,picks u v c p⟩


end AtThree

end Arrays
end Labels
end Native
end
end WeakUnits.Cells
