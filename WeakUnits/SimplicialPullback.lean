module
public import WeakUnits.MappingPathLifts

@[expose] public section

/-! # Pullback projections and relative lifting in simplicial sets -/
namespace WeakUnits.Pasting
open Theta (times)
open Cylinder (const)
variable {K L X Y Z : Simp} {U V W : Sub K} {n m k : Nat}

variable {A B C D : Simp}
open Theta.Site (simplexMap)

namespace Fork
variable {f : Map X Z} {g : Map Y Z}

structure Pair (f : Map X Z) (g : Map Y Z) (n : Nat) where
  fst : X.obj n
  snd : Y.obj n
  meet : f.app fst = g.app snd

theorem Pair.ext {a b : Pair f g n} (l : a.fst = b.fst) (r : a.snd = b.snd) : a = b := by
  cases a
  cases b
  cases l
  cases r
  rfl

def obj (f : Map X Z) (g : Map Y Z) : Simp where
  obj := Pair f g
  act u t := ⟨X.act u t.fst,Y.act u t.snd,(f.natural u _).trans
    ((congrArg (Z.act u) t.meet).trans (g.natural u _).symm)⟩
  ident _ := Pair.ext (X.ident _) (Y.ident _)
  comp u v _ := Pair.ext (X.comp u v _) (Y.comp u v _)

def first (f : Map X Z) (g : Map Y Z) : Map (obj f g) X := ⟨Pair.fst,fun _ _ => rfl⟩
def last (f : Map X Z) (g : Map Y Z) : Map (obj f g) Y := ⟨Pair.snd,fun _ _ => rfl⟩

def pair (a : Map A X) (b : Map A Y) (e : ∀ {n} (x : A.obj n), f.app (a.app x) = g.app (b.app x)) :
    Map A (obj f g) :=
  ⟨fun x => ⟨_,_,e x⟩,fun u x => Pair.ext (a.natural u x) (b.natural u x)⟩

def make (a : PartialMap U X) (b : PartialMap U Y) (e : a.post f = b.post g) :
    PartialMap U (obj f g) :=
  ⟨fun x h => ⟨_,_,val_eq e x h⟩,fun u x h => Pair.ext (a.natural u x h) (b.natural u x h)⟩

theorem liftsFirst {i : Below U V} (h : Lifts g i) : Lifts (first f g) i := by
  intro p q e
  obtain ⟨v,l,r⟩ := h (p.post (last f g)) (q.post f)
    (PartialMap.ext fun x w => ((p.val x w).meet).symm.trans (congrArg f.app (val_eq e x w)))
  exact ⟨make q v r.symm,PartialMap.ext fun x w =>
    Pair.ext (val_eq e x w).symm (val_eq l x w),rfl⟩

theorem first_trivial (h : TrivialFibration g) : TrivialFibration (first f g) :=
  fun i => liftsFirst (h i)

theorem first_kan (h : KanFibration g) : KanFibration (first f g) :=
  fun i w => liftsFirst (h i w)

theorem lift {a : Map A X} {b : Map A Y}
    {e : ∀ {n} (x : A.obj n), f.app (a.app x) = g.app (b.app x)}
    (h : TrivialFibration (pair a b e)) (i : Below U V) (p : PartialMap U A)
    (q : PartialMap V X) (s : PartialMap V Y) (w : q.post f = s.post g)
    (l : p.post a = q.restr i) (r : p.post b = s.restr i) :
    ∃ v : PartialMap V A, v.restr i = p ∧ v.post a = q ∧ v.post b = s := by
  obtain ⟨v,t,z⟩ := h i p (make q s w) (PartialMap.ext fun x y => Pair.ext
    (val_eq l x y) (val_eq r x y))
  exact ⟨v,t,PartialMap.ext fun x y => congrArg Pair.fst (val_eq z x y),
    PartialMap.ext fun x y => congrArg Pair.snd (val_eq z x y)⟩

end Fork
end WeakUnits.Pasting
