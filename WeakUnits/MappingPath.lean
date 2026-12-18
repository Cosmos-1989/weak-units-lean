module
public import WeakUnits.PathObjectKan
public import WeakUnits.KanEquivalence

@[expose] public section

/-! # The mapping path factorization, natural in commutative squares -/
namespace WeakUnits.Pasting
open Theta (times)
open Cylinder (const)
variable {K L X Y Z : Simp} {U V W : Sub K} {n m k : Nat}

variable {A B C D : Simp}
open Theta.Site (simplexMap)

namespace MappingPath
open PathObject Track
variable {f : Map X Y} {g : Map A B} {r : Map C D}

structure Datum (f : Map X Y) (n : Nat) where
  source : X.obj n
  line : (path Y).obj n
  eq : f.app source = (ev Y 0).app line

theorem Datum.ext {a b : Datum f n} (s : a.source = b.source) (l : a.line = b.line) :
    a = b := by cases a; cases b; cases s; cases l; rfl

def obj (f : Map X Y) : Simp where
  obj := Datum f
  act u t := ⟨X.act u t.source,(path Y).act u t.line,(f.natural u _).trans
    ((congrArg (Y.act u) t.eq).trans ((ev Y 0).natural u _).symm)⟩
  ident _ := Datum.ext (X.ident _) rfl
  comp u v _ := Datum.ext (X.comp u v _) rfl

def first (f : Map X Y) : Map (obj f) X := ⟨Datum.source,fun _ _ => rfl⟩
def route (f : Map X Y) : Map (obj f) (path Y) := ⟨Datum.line,fun _ _ => rfl⟩
def last (f : Map X Y) : Map (obj f) Y := (route f).thenMap (ev Y 1)

def steady (Y : Simp) : Map Y (path Y) where
  app y := ⟨fun v => Y.act v.2 y,fun u v => (Y.comp u v.2 y).symm⟩
  natural u y := Map.ext fun v => Y.comp v.2 u y

def sectionMap (f : Map X Y) : Map X (obj f) where
  app t := ⟨t,(steady Y).app (f.app t),(Y.ident _).symm⟩
  natural u t := Datum.ext rfl ((congrArg (steady Y).app (f.natural u t)).trans
    ((steady Y).natural u _))

theorem factored (f : Map X Y) : (sectionMap f).thenMap (last f) = f :=
  Map.ext fun _ => Y.ident _

def induced (a : Map X A) (b : Map Y B) (h : ∀ {n} (x : X.obj n), b.app (f.app x) = g.app (a.app x)) :
    Map (obj f) (obj g) where
  app t := ⟨a.app t.source,(Functions.post _ b).app t.line,(h t.source).symm.trans
    (congrArg b.app t.eq)⟩
  natural u _ := Datum.ext (a.natural u _) rfl

theorem natural (a : Map X A) (b : Map Y B)
    (h : ∀ {n} (x : X.obj n), b.app (f.app x) = g.app (a.app x)) (x : X.obj n) :
    (induced a b h).app ((sectionMap f).app x) = (sectionMap g).app (a.app x) :=
  Datum.ext rfl (Map.ext fun v =>
    (b.natural v.2 _).trans (congrArg (B.act v.2) (h x)))

end MappingPath
end WeakUnits.Pasting
