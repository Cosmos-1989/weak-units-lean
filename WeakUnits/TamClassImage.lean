module
public import WeakUnits.TamCompleteInput
public import WeakUnits.TamRecCriterion

@[expose] public section

/-! # The map from inner equivalence classes to ambient connected components -/

namespace WeakUnits.Tamsamani.Coordinates
open Theta (Cat Pre Transform InjectiveFibrant)
open Theta.Positive.Rect (delta)
open Theta.Positive.Rect renaming product → grid
open Pasting (Arrow Simp Map HEquiv SimpIso TrivialFibration KanObject)
noncomputable section
variable {m n k l r : Nat} {p q s : Shape n} {X Y Z : Space.{0} n}
    {U V : Pre (grid n)}

open Transfer
open Theta.Positive.Rect.Tuple renaming Points → Pts, fibre → EF, atVertex → nodeAt
open Theta.Positive.Rect.Prolong.Full.InnerIndex (lane laneMap move)
variable {A B : Space.{0} (n+1)} {S T : Pre (grid (n+1))}

open Recursive.Essential (Obj Cell Eqv Step Related pair face eqv_map)
open Theta.Positive.Rect.Tuple (walk connected)
open Theta.Positive.Rect.Multi (Fold TopHoms)

open Recursive.Essential (FibreDK Input Diagram detect_T comparison_span)
open Theta.Positive.Rect.Multi (truncated truncated_iff)
open Ordinary (RelFun)

open Recursive.Essential (pull label cl_eq represented reflected globular mul_restrict
  d02 d13 d012 d123 identity multiply hit_three isomorphic)
open Theta.Positive.Rect.Prolong.Full (AxisComplete identityAt side)
open Theta.Positive.Rect.Prolong.Full renaming axis → level
variable {x y : Obj A}

def Chart.root (c : Chart X U) : Map (axis X (zero n)) (U.obj (grid n).pt) :=
  (c.simp (zero n)).to.thenMap (U.act (baseMap n))

def Chart.height (c : Chart A S) (m : Nat) : Chart (layer A m) (lane S m) where
  map := ⟨fun x => c.map.app x,fun _ _ _ => c.map.nat _ _ _⟩
  iso p k := c.iso (cons m p) k

def Chart.image (c : Chart X U) (x : Obj (D X)) : (U.obj (grid n).pt).components :=
  c.root.components (pcMap (inclusion X) (zero n) x)

def Chart.separates (c : Chart X U) :=
  ∀ x y : Obj (D X), Eqv (D X) x y → c.image x = c.image y

def Chart.atLevel (c : Chart A S) (x : Cell (D A) m) : (level S m).components :=
  (c.height m).root.components (pcMap (inclusion A) (cons m (zero n)) x)

theorem Chart.atLevel_pack (c : Chart A S) (a : Tuple A m) (x : Obj (D (fibre A a))) :
    c.atLevel (m := m) (((Recursive.splitD A m).inj a).app x) =
      ((Theta.Positive.Rect.Tuple.forget S (c.list a)).val (grid n).pt).components
        ((c.cut a).image x) := by
  induction x using Quotient.inductionOn with | _ x => rfl

theorem Chart.label_image (c : Chart A S) (h : ∀ a : Tuple A m, (c.cut a).separates)
    {u v : Cell (D A) m} (e : label (D A) u = label (D A) v) :
    c.atLevel u = c.atLevel v := by
  let L := Recursive.splitD A m
  obtain ⟨a,x,rfl⟩ := L.cover (p := zero n) (k := 0) u
  obtain ⟨b,y,rfl⟩ := L.cover (p := zero n) (k := 0) v
  have l := cl_eq.mp e
  have w := Recursive.Essential.separated L x y l
  subst b
  exact (c.atLevel_pack a x).trans
    ((congrArg _ (h a x y (Recursive.Essential.reflect L x y l))).trans
      (c.atLevel_pack a y).symm)

end
end WeakUnits.Tamsamani.Coordinates
