module
public import WeakUnits.TwinProduct
public import WeakUnits.SelectedTriangles

@[expose] public section

/-! # A selected pair of diagrams at the two levels of a globe collapse -/
namespace WeakUnits.Cells
open Theta Theta.Site Theta.Strings Theta.Collapse.Wreath Fibres Theta.Positive
variable {B : Type} {n d : Nat} {S : Signature B d} {i j : Fin 4} {a b c : B}
namespace Family
noncomputable section

structure Couple {F : Family S n} (G : Grids F) (D : Disks.Pair n) (a : B) where
  base : (F.nerve a).obj D.low
  cell : (F.nerve a).obj D.high
  bot : G.has base
  top : G.has cell
  same : ∀ i, (F.nerve a).res (D.faces.face i) cell = base

namespace Couple
variable {F : Family S n} {G : Grids F} {D : Disks.Pair n} {X : Pre (theta n)}

def mul (k : S.P i a b c) (u : Couple G D a) (v : Couple G D b) : Couple G D c where
  base := F.act k u.base v.base
  cell := F.act k u.cell v.cell
  bot := G.mul k _ _ u.bot v.bot
  top := G.mul k _ _ u.top v.top
  same j := (F.natural _ _ _ _).trans (both (F.act k) (u.same j) (v.same j))

def Moves (u : Couple G D a) (p : Values G X) :=
  Twin.Motion X D.faces.face D.down (p.val _ u.bot) (p.val _ u.top)

theorem congr {u v : Couple G D a} {p : Values G X} (w : u.Moves p)
    (s : u.base = v.base) (t : u.cell = v.cell) : v.Moves p :=
  Twin.Motion.congr w (p.congr s) (p.congr t)

end Couple

def Values.Paired {F : Family S n} {G : Grids F} {X : Pre (theta n)} (p : Values G X) :=
  ∀ {D : Disks.Pair n} {i a b c} (k : S.P i a b c) (u : Couple G D a) (v : Couple G D b),
    u.Moves p → v.Moves p → (Couple.mul k u v).Moves p

namespace Mark
variable {F : Family S (n+1)} {A : Layer S} (M : Mark F A) (G : Grids M.inside)
    (h : d < 4) {L : Layer A.next} (N : Mark M.inside L)
    {X : Pre (theta (n+1))} (p : Values (M.select G h) X)
    (w : ∀ {a} (t : L.X a), G.has (a := a) (x := (theta n).pt) (N.val t))
    {x y z : A.X a}

variable {D : Disks.Pair n} {l : A.Ends}

def raise (u : Couple G D l) : Couple (M.select G h) (Disks.step D) l.wall where
  base := u.base.val
  cell := u.cell.val
  bot := M.suspend G h (p := l.src) (q := l.tgt) u.base u.bot
  top := M.suspend G h (p := l.src) (q := l.tgt) u.cell u.top
  same j := congrArg Subtype.val (u.same j)

theorem moves_iff (u : Couple G D l) :
    u.Moves (M.down G h p) ↔ (M.raise G h u).Moves p := Iff.rfl

end Mark
end
end Family
end WeakUnits.Cells
