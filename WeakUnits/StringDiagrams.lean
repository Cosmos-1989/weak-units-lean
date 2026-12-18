module
public import WeakUnits.PathComparison

@[expose] public section

/-! # Strings of composable columns in simplicial sets -/
namespace WeakUnits.Pasting
open Theta (times)
open Cylinder (const)
variable {K L X Y Z : Simp} {U V W : Sub K} {n m k : Nat}

variable {A B C D : Simp}
open Theta.Site (simplexMap)

variable {r : Nat}

structure StringDiagram (r : Nat) where
  points : Simp
  edge : Fin r → Simp
  src : ∀ i, Map (edge i) points
  dst : ∀ i, Map (edge i) points

namespace StringDiagram
variable {P Q R : StringDiagram r}

structure Entry (P : StringDiagram r) (n : Nat) where
  vertex : Fin (r+1) → P.points.obj n
  column : ∀ i, (P.edge i).obj n
  left : ∀ i, (P.src i).app (column i) = vertex i.castSucc
  right : ∀ i, (P.dst i).app (column i) = vertex i.succ

theorem Entry.ext {a b : Entry P n} (h : ∀ i, a.vertex i = b.vertex i)
    (k : ∀ i, a.column i = b.column i) : a = b := by
  cases a
  cases b
  cases funext h
  cases funext k
  rfl

def strings (P : StringDiagram r) : Simp where
  obj := P.Entry
  act u t :=
    { vertex i := P.points.act u (t.vertex i)
      column i := (P.edge i).act u (t.column i)
      left i := ((P.src i).natural u _).trans (congrArg (P.points.act u) (t.left i))
      right i := ((P.dst i).natural u _).trans (congrArg (P.points.act u) (t.right i)) }
  ident _ := Entry.ext (fun _ => P.points.ident _) (fun i => (P.edge i).ident _)
  comp u v _ := Entry.ext (fun _ => P.points.comp u v _) (fun i => (P.edge i).comp u v _)

def vertex (P : StringDiagram r) (i : Fin (r+1)) : Map P.strings P.points :=
  ⟨fun t => t.vertex i,fun _ _ => rfl⟩

def column (P : StringDiagram r) (i : Fin r) : Map P.strings (P.edge i) :=
  ⟨fun t => t.column i,fun _ _ => rfl⟩

structure Hom (P Q : StringDiagram r) where
  base : Map P.points Q.points
  arrow : ∀ i, Map (P.edge i) (Q.edge i)
  left : ∀ {n} i (t : (P.edge i).obj n), (Q.src i).app ((arrow i).app t) = base.app ((P.src i).app t)
  right : ∀ {n} i (t : (P.edge i).obj n), (Q.dst i).app ((arrow i).app t) = base.app ((P.dst i).app t)

namespace Hom
variable (f : Hom P Q)

def map : Map P.strings Q.strings where
  app t :=
    { vertex i := f.base.app (t.vertex i)
      column i := (f.arrow i).app (t.column i)
      left i := (f.left i _).trans (congrArg f.base.app (t.left i))
      right i := (f.right i _).trans (congrArg f.base.app (t.right i)) }
  natural u _ := Entry.ext (fun _ => f.base.natural u _) (fun i => (f.arrow i).natural u _)

def based (i : Fin r) : Map (P.edge i) (Fork.obj (Q.src i) f.base) :=
  Fork.pair (f.arrow i) (P.src i) (f.left i)

end Hom

end StringDiagram
end WeakUnits.Pasting
