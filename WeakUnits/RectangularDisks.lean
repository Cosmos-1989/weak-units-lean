module
public import WeakUnits.GlobeCollapses

@[expose] public section

/-! # The precise rectangular representative of every globe collapse -/
namespace WeakUnits.Theta
open Site

open Pasting (Arrow Simp Map simplex)
variable {C : Cat} {X Y Z T : Pre C} {K L M : Simp} {x y : C.Obj} {n m k : Nat}

open Strings Collapse.Wreath Positive
namespace Disks

structure Directed (C : Cat) where
  high : C.Obj
  low : C.Obj
  down : C.hom high low

def Directed.image {D : Cat} (F : Fun C D) (d : Directed C) : Directed D :=
  ⟨_,_,F.map d.down⟩

def Directed.raise (d : Directed C) : Directed (Rect.delta C) :=
  ⟨(1,d.high),(1,d.low),(Arrow.ident 1,d.down)⟩

noncomputable def Directed.lift (d : Directed C) : Directed (wreath C) :=
  ⟨_,_,up d.down⟩

def Directed.drop (C : Cat) : Directed (Rect.delta C) :=
  ⟨(1,C.pt),(0,C.pt),(Arrow.drop 1,C.unit C.pt)⟩

noncomputable def Pair.dir (p : Pair n) : Directed (theta n) := ⟨_,_,p.down⟩

open Rect

def disk : (n : Nat) → Fin n → Directed (product n)
  | 0 => Fin.elim0
  | n+1 => Fin.cases (.drop (product n)) (fun i => (disk n i).raise)

theorem point_rect (n) : (rho n).obj (product n).pt = (theta n).pt := by
  cases n with
  | zero => rfl
  | succ n => exact congrArg (Shape.mk 0) (funext fun i => Fin.elim0 i)

theorem first_rect (n) :
    (Directed.drop (product n)).image (rho (n+1)).toFun = (start n).dir := by
  have h (x : (theta n).Obj) (f : (theta n).hom x x) (e : x = (theta n).pt) :
      (⟨block 1 x,block 0 x,uniform (Arrow.drop 1) f⟩ : Directed (theta (n+1))) =
        (start n).dir := by
    subst x
    exact congrArg (Directed.mk (C := theta (n+1)) (block 1 (theta n).pt) (block 0 (theta n).pt))
      ((theta (n+1)).unique (uniform (Arrow.drop 1) f))
  exact h _ ((rho n).map ((product n).unit (product n).pt)) (point_rect n)

theorem rectangular (n) (i : Fin n) :
    (disk n i).image (rho n).toFun = (pair n i).dir := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    refine Fin.cases (first_rect n) (fun j => ?_) i
    exact congrArg Directed.lift (ih j)

def coordinates (n) : Collapses (product n) :=
  ⟨Fin n,fun i => (disk n i).high,fun i => (disk n i).low,fun i => (disk n i).down⟩

end Disks
end WeakUnits.Theta
