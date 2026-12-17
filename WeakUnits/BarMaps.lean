module
public import WeakUnits.LastVertex

@[expose] public section

/-! # Maps of simplicial categories and reindexing the simplicial replacement -/
namespace WeakUnits.Bar
open Ordinary Pasting
variable {J K L : Category.{0,0}} {m n k : Nat}

namespace System
variable {A B D : System}

structure Hom (A B : System) where
  val : ∀ n, Fun (A.cat n) (B.cat n)
  natural : ∀ {m n} (u : Arrow m n), seq (A.act u) (val m) = seq (val n) (B.act u)

def Hom.induce (f : Hom A B) : Map A.diag B.diag where
  app p := p.post (f.val _)
  natural := by
    intro m n u p
    exact congrArg (fun z => (p.res u).post z) (f.natural u)

end System

namespace Diagram
variable {P : Diagram J} {Q : Diagram K} {R : Diagram L}

structure Hom (P : Diagram J) (Q : Diagram K) where
  idx : Fun J K
  val : ∀ x, Map (P.obj x) (Q.obj (idx.obj x))
  natural : ∀ {x y n} (f : J.Hom x y) (t : (P.obj y).obj n),
    (val x).app ((P.res f).app t) = (Q.res (idx.map f)).app ((val y).app t)

namespace Hom
variable (f : Hom P Q)

def atLevel (n) : Fun (P.elements n) (Q.elements n) where
  obj t := ⟨f.idx.obj t.idx,(f.val t.idx).app t.val⟩
  map := by
    intro a b g
    exact ⟨f.idx.map g.val,(f.natural g.val b.val).symm.trans
      (congrArg (f.val a.idx).app g.property)⟩
  one _ := Subtype.ext (f.idx.one _)
  mul _ _ := Subtype.ext (f.idx.mul _ _)

def system : System.Hom P.replacement Q.replacement where
  val := f.atLevel
  natural := by
    intro m n u
    have h (a : P.Point n) :
        (f.atLevel m).obj ((P.operator u).obj a) =
        (Q.operator u).obj ((f.atLevel n).obj a) :=
      congrArg (Point.mk (f.idx.obj a.idx)) ((f.val _).natural u _)
    exact fun_ext h (fun a b g => Q.across (h a) (h b) _ _ HEq.rfl)

def induce : Map P.hocolim Q.hocolim := f.system.induce

def thenHom (g : Hom Q R) : Hom P R where
  idx := seq f.idx g.idx
  val i := (f.val i).thenMap (g.val (f.idx.obj i))
  natural := by
    intro a b n h t
    exact (congrArg (g.val (f.idx.obj a)).app (f.natural h t)).trans (g.natural _ _)

theorem through (g : Hom Q R) :
    (f.thenHom g).induce = f.induce.thenMap g.induce := rfl

end Hom
end Diagram
end WeakUnits.Bar
