module
public import WeakUnits.MovingIdentities

@[expose] public section

/-! # Families of spine labels as maps to the relative Segal target -/
namespace WeakUnits.Theta
open Site

open Pasting (Arrow Simp Map simplex)
variable {C : Cat} {X Y Z T : Pre C} {K L M : Simp} {x y : C.Obj} {n m k : Nat}

namespace Positive
open Strings Collapse.Wreath
variable {D : Cat} {W : Wide C} {V : Wide D} {F : Index V W}

variable {P Q R G H : Space W}
open Pasting (KanFibration TrivialFibration KanObject HEquiv Homotopic Homotopy)

namespace Unital
noncomputable section
open Entire (whole)
open Pasting (Sub)
variable {B : Collapses C}

open Ordinal (Vtx Surj atVertex)
variable {S A H D E R : Shape C}

namespace Repetition

open Ordinal (size old fresh down)
variable {a b c : Term S}

variable {T X : Pre (wreath C)}

open Pasting.Track (slab plug stationary)
open Outer (ob arr one dom cod)

structure Row (T : Pre (wreath C)) (A : Shape C) (K : Simp) where
  point : Vtx A.len → Map K (ob T)
  arrow : (i : Fin A.len) → Map K (T.obj (susp (A.slot i)))
  left : ∀ i, alongL (T := T) (x := A.slot i) (arrow i) = point i.castSucc
  right : ∀ i, alongR (T := T) (x := A.slot i) (arrow i) = point i.succ

def read (T : Pre (wreath C)) (A : Shape C) (q : Map K (T.obj A)) : Row T A K where
  point i := q.thenMap (T.act (vertex A i.val (Nat.le_of_lt_succ i.isLt)))
  arrow j := q.thenMap (T.act (column A j))
  left j := Pasting.Map.ext fun t => (T.comp _ _ _).trans
    (congrArg (fun f => (T.act f).app (q.app t)) (edge_left j _))
  right j := Pasting.Map.ext fun t => (T.comp _ _ _).trans
    (congrArg (fun f => (T.act f).app (q.app t)) (edge_right j _))

namespace Row
open Pasting.Over.Fields
variable {u v : Row T A K}

theorem ext (h : ∀ i, u.point i = v.point i) (k : ∀ i, u.arrow i = v.arrow i) : u = v := by
  cases u
  cases v
  cases funext h
  cases funext k
  rfl

def reindex (u : Row T A K) (f : Map L K) : Row T A L where
  point i := f.thenMap (u.point i)
  arrow i := f.thenMap (u.arrow i)
  left i := congrArg f.thenMap (u.left i)
  right i := congrArg f.thenMap (u.right i)

def spans (u : Row T A K) : Map K ((ground T).spans A).space where
  app t := ⟨⟨(),fun i => (u.point i).app t,fun _ => rfl⟩,fun i => (u.arrow i).app t,
    fun i => Boundary.Pair.ext (congrArg (fun f => Map.app f t) (u.left i))
      (congrArg (fun f => Map.app f t) (u.right i))⟩
  natural f t := Record.ext (Record.ext rfl fun i => (u.point i).natural f t)
    fun i => (u.arrow i).natural f t

theorem injective (h : u.spans = v.spans) : u = v :=
  ext (fun i => Pasting.Map.ext fun t => congrArg (fun z : Map K ((ground T).spans A).space => (Map.app z t).key.item i) h)
    (fun i => Pasting.Map.ext fun t => congrArg (fun z : Map K ((ground T).spans A).space => (Map.app z t).item i) h)

theorem lift (k : Adequate T) (u : Row T A K) :
    ∃ q : Map K (T.obj A), read T A q = u := by
  obtain ⟨q,l⟩ := Pasting.TrivialFibration.lift_map (k.spinal A) u.spans
  exact ⟨q,injective l⟩

theorem lift_path (k : Adequate T) {f g : Map K (T.obj A)} (u : Row T A (slab K))
    (h : u.reindex (plug K 0) = read T A f) (l : u.reindex (plug K 1) = read T A g) :
    Homotopic f g := by
  obtain ⟨s,a,b,_⟩ := Pasting.Track.both (k.spinal A) f g u.spans
    (congrArg spans h.symm) (congrArg spans l.symm)
  exact (.of_eq a.symm : Homotopic _ _).trans ((Pasting.Track.journey s).trans (.of_eq b))

end Row

end Repetition
end
end Unital

end Positive
end WeakUnits.Theta
