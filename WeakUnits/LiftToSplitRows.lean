module
public import WeakUnits.NormalizeObjectRows

@[expose] public section

/-! # Factoring maps through the split family when their zero row factors through the objects -/
namespace WeakUnits.Theta.Positive.Rect.Algebra
open Pasting (Arrow Simp Map HEquiv KanObject KanFibration SimpIso)
open Ordinary (Relative RelFun LocalizedInverses)
open Bisimplex.Total.Families
noncomputable section
variable {C : Cat} {m n p k l : Nat} {x y t : C.Obj} {S T : Simp}

variable {M N : Bundle C} {A B : Diagram C}
open Prolong
open Prolong.Full (rows)
open Pasting (TrivialFibration)
variable {X Y Z : Pre (delta C)}
open Prolong.Full.InnerIndex (lane laneMap)

namespace Split
variable (a : Transform M.space Y) (b : Map (Bundle.objects M) (centre Y))

def Factors (a : Transform M.space Y) (b : Map (Bundle.objects M) (centre Y)) : Prop :=
  ∀ x : C.Obj, a.val (0,x) = ((objectMap M x).thenMap b).thenMap ((lane Y 0).act (C.last x))

theorem reads (M : Bundle C) (i : Fin (n+1)) (x : C.Obj) (t : (M.space.obj (n,x)).obj k) :
    (objectMap M x).app ((Tuple.coords M.space n x).app t i) = (M.proj.val (n,x)).app t i :=
  congrFun (M.proj.natural (x := (0,x)) (y := (n,x)) (Arrow.pick i,C.unit x) t) 0

theorem meet (e : Factors a b) (i : (delta C).Obj) (t : (M.space.obj i).obj k) :
    (Tuple.coords Y i.1 i.2).app ((a.val i).app t) =
      (Fixed.labels (rows Y) i.1 i.2).app
        ((applyMap i.1 b).app ((M.proj.val i).app t)) := by
  refine (Tuple.coords_square a i.2 t).trans ?_
  apply funext
  intro j
  exact (congrArg (fun f => Map.app f ((Tuple.coords M.space i.1 i.2).app t j)) (e i.2)).trans
    (congrArg (fun v => ((lane Y 0).act (C.last i.2)).app (b.app v)) (reads M j i.2 t))

def lift (t : InjectiveFibrant Y) (e : Factors a b) : M.Hom (family t) where
  base := b
  val :=
    { val := fun i => Pasting.Fork.pair (a.val i)
        ((M.proj.val i).thenMap (applyMap i.1 b)) (meet a b e i)
      natural := fun u z => Pasting.Fork.Pair.ext (a.natural u z)
        (congrArg (applyMap _ b).app (M.proj.natural u z)) }
  over := rfl

theorem lift_weak (s : Based M) (t : Reduced Y) (e : Factors a b) (w : Theory.Pointwise a) :
    Family.Weak (lift a b t.fibrant e) :=
  (based_total s (based _) _).mpr fun i =>
    HEquiv.cancel_right (pointwise t.fibrant t.zero i) (w i)

end Split

end
end WeakUnits.Theta.Positive.Rect.Algebra
