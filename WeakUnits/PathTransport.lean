module
public import WeakUnits.MappingPathLifts

@[expose] public section

/-! # Uniform transport along a path from either end of a Kan fibration -/
namespace WeakUnits.Pasting
open Theta (times)
open Cylinder (const)
variable {K L X Y Z : Simp} {U V W : Sub K} {n m k : Nat}

variable {A B C D : Simp}
open Theta.Site (simplexMap)

namespace Transport
open Track PathObject
variable {p : Map X Y} {i j : Fin 2}

structure LiftAt (p : Map X Y) (i : Fin 2) (n : Nat) where
  pt : X.obj n
  step : (path Y).obj n
  atSide : p.app pt = (ev Y i).app step

theorem LiftAt.ext {a b : LiftAt p i n} (e : a.pt = b.pt) (t : a.step = b.step) : a = b := by
  cases a
  cases b
  cases e
  cases t
  rfl

def data (p : Map X Y) (i : Fin 2) : Simp where
  obj := LiftAt p i
  act u t := ⟨X.act u t.pt,(path Y).act u t.step,(p.natural u _).trans
    ((congrArg (Y.act u) t.atSide).trans ((ev Y i).natural u _).symm)⟩
  ident _ := LiftAt.ext (X.ident _) rfl
  comp u v _ := LiftAt.ext (X.comp u v _) rfl

def mark (p : Map X Y) (i : Fin 2) : Map (data p i) X := ⟨LiftAt.pt,fun _ _ => rfl⟩

def travel (p : Map X Y) (i : Fin 2) : Map (slab (data p i)) Y where
  app x := x.1.step.app (x.2,Arrow.ident _)
  natural u x := x.1.step.natural u (x.2,Arrow.ident _)

theorem carry (k : KanFibration p) (i j : Fin 2) :
    ∃ g : Map (data p i) X, ∀ {n} (t : (data p i).obj n), p.app (g.app t) = (ev Y j).app t.step := by
  obtain ⟨l,_,_,h⟩ := Track.relative (U := empty _) k (mark p i) (travel p i) i
    (fun t => t.atSide) (fun _ w => False.elim w)
  exact ⟨⟨fun t => l.app (t,const j _),fun u t => l.natural u (t,const j _)⟩,
    fun t => h t (const j _)⟩

structure Anchors (p : Map X Y) where
  choose : ∀ {n}, Y.obj n → Fin (n+1) → X.obj n
  over : ∀ {n} (y : Y.obj n) i, p.app (choose y i) = y
  stable : ∀ {m n} (u : Arrow m n) (y : Y.obj n) (i : Fin (m+1)),
    X.act u (choose y ⟨_,Nat.lt_succ_of_le (u.bound i.val (Nat.le_of_lt_succ i.isLt))⟩) =
      choose (Y.act u y) i

end Transport
end WeakUnits.Pasting
