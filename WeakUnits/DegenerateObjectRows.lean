module
public import WeakUnits.SplitStringFunctor
public import WeakUnits.PushoutMapping
public import WeakUnits.Cobase

@[expose] public section

/-! # The totally degenerate row is a functorial subpresheaf in every outer degree -/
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

namespace Normalize
open Prolong.Full.InnerIndex (move move_id move_comp move_natural)

def constant (C : Cat) (S : Simp) : Pre C where
  obj _ := S
  act _ := Pasting.identity S
  ident _ := rfl
  comp _ _ _ := rfl

def constantMap (C : Cat) (f : Map S T) :
    Transform (constant C S) (constant C T) := ⟨fun _ => f,fun _ _ => rfl⟩

def zero (X : Pre (delta C)) : Transform (Tuple.lift (lane X 0)) X where
  val i := (move X (Arrow.drop i.1)).val i.2
  natural := by
    rintro ⟨n,x⟩ ⟨m,y⟩ k ⟨u,a⟩ t
    refine (X.comp (x := (n,x)) (y := (0,x)) (z := (0,y))
      (Arrow.drop n,C.unit x) (Arrow.ident 0,a) t).trans ?_
    refine Eq.trans ?_ (X.comp (x := (n,x)) (y := (m,y)) (z := (0,y))
      (u,a) (Arrow.drop m,C.unit y) t).symm
    exact congrArg (fun b => (X.act (x := (n,x)) (y := (0,y)) b).app t)
      (Prod.ext rfl ((C.left a).trans (C.right a).symm))

theorem at_zero (X : Pre (delta C)) (x : C.Obj) (t : (X.obj (0,x)).obj k) :
    ((zero X).val (0,x)).app t = t :=
  SmallObject.apply_eq (x := x)
    ((congrArg (move X) Arrow.zero).trans (move_id X 0)) t

theorem mono (X : Pre (delta C)) : SmallObject.Mono (zero X) := by
  rintro ⟨n,x⟩ k v w h
  let u := Arrow.pick (n := n) 0
  have e := (move_comp X u (Arrow.drop n)).trans
    ((congrArg (move X) Arrow.zero).trans (move_id X 0))
  exact (SmallObject.apply_eq (x := x) e v).symm.trans
    ((congrArg ((move X u).val x).app h).trans (SmallObject.apply_eq (x := x) e w))

theorem zero_natural (f : Transform X Y) :
    (zero X).thenMap f = (Tuple.liftMap (laneMap f 0)).thenMap (zero Y) :=
  Transform.ext fun i _ t => SmallObject.apply_eq (x := i.2)
    (move_natural f (Arrow.drop i.1)) t

def collapse (M : Bundle C) :
    Transform (Tuple.lift (lane M.space 0)) (constant (delta C) (Bundle.objects M)) :=
  ⟨fun i => objectMap M i.2,fun a t => congrArg (fun g => Map.app g t) (in_zero M a.2)⟩

theorem collapse_natural (f : M.Hom N) :
    (collapse M).thenMap (constantMap (delta C) f.base) =
      (Tuple.liftMap (laneMap f.val 0)).thenMap (collapse N) :=
  Transform.ext fun i _ t => congrArg (fun g => Map.app g t) (object_square f i.2).symm

end Normalize

end
end WeakUnits.Theta.Positive.Rect.Algebra
