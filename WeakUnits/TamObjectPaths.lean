module
public import WeakUnits.TamWalkingIso

@[expose] public section

/-! # Connected object vertices give isomorphic objects after discretization -/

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

theorem lift_joined {W : Space.{0} n} (g : Globular W) (f : Hom W X)
    {x y : Obj W} (e : Eqv W x y) :
    Eqv (D X) (dobj X (f.app x)) (dobj X (f.app y)) := by
  let p := (lift g f).comp (left X)
  have b (x : Obj W) : p.app x = dobj X (f.app x) := by
    apply congrArg (cls (H X))
    apply Subtype.ext
    change X.res (Op.ident _) (Delta.point 0) (f.app x) = f.app x
    rw [(Delta.to_zero (Delta.point 0)).trans (Delta.to_zero (Delta.ident 0)).symm]
    exact X.ident _
  exact (b x) ▸ (b y) ▸ (eqv_map p e)

def Chart.obj (c : Chart A S) (x : Obj A) := object S (c.map.app x)

theorem Chart.obj_onto (c : Chart A S) (y : (S.obj (0,(grid n).pt)).obj 0) :
    ∃ x, c.obj x = y := by
  obtain ⟨x,h⟩ := (c.iso (zero _) 0).2 (fromObject S y)
  exact ⟨x,(congrArg (object S) h).trans (object_from S y)⟩

theorem Chart.obj_one (c : Chart A S) : Function.Injective c.obj :=
  fun {_ _} h => (c.iso _ _).1 ((from_object _ _).symm.trans
    ((congrArg (fromObject S) h).trans (from_object _ _)))

theorem at_tip (f : Transform (walk (grid n)) S) (i : Fin 2) :
    object S ((readMap (n := n+1) f).app (tip n i)) =
      (f.val (0,(grid n).pt)).app (m := 0) (fun _ => i) :=
  object_natural (S := walk (grid n)) f (tip n i)

theorem Chart.related (c : Chart A S) (k : InjectiveFibrant S) {x y : Obj A}
    (e : (S.obj (0,(grid n).pt)).cls (c.obj x) = (S.obj (0,(grid n).pt)).cls (c.obj y)) :
    Eqv (D A) (dobj A x) (dobj A y) := by
  let v : Pts S 1 := fun i => if i.val = 0 then c.obj x else c.obj y
  obtain ⟨f,b⟩ := connected k v (Theta.Positive.Rect.Tuple.two rfl e)
  let a : Hom (interval n) A := (readMap f).comp (Recursive.inverse c.iso)
  have d (i : Fin 2) : c.obj (a.app (tip n i)) = v i :=
    (congrArg (object S) (Recursive.back c.iso _)).trans ((at_tip f i).trans (b i))
  have j : a.app (tip n 0) = x := c.obj_one (d 0)
  have l : a.app (tip n 1) = y := c.obj_one (d 1)
  exact j ▸ l ▸ lift_joined (interval_globular n) a (joined n 0 1)

end
end WeakUnits.Tamsamani.Coordinates
