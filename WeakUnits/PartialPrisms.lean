module
public import WeakUnits.IntervalTiles

@[expose] public section

/-! # Families in the prism with prescribed ends, sides and vertical equivalence edges -/
namespace WeakUnits.Rezk.Kan
open Tamsamani Transfer
noncomputable section
open Classical
universe u v w z
namespace MG
variable {m n k l a b c : Nat} {p q r : Shape 1}
open CSS (row rowMap spine walking origin)
open Rows (act)
variable {Z : Space.{1} 1} {T : Space.{u} 0}
namespace Tile
open Repeat Axis
variable {i : Fin (m+1)} {t : Delta n 1} {u : Delta n m} {r : Nat}
variable {V : Part T}
abbrev Prism (m : Nat) (T : Space.{u} 0) := prod (block hor 1) (tensor m T)

def Good (g : Hom (Prism m T) Z) : Prop :=
  ∀ (i : Fin (m+1)) (x : T.pt () 0), Weak Z (g.app (Delta.ident 1,stay i,x))

def piece (i : Fin (m+1)) (T : Space.{u} 0) : Hom (tensor (m+1) T) (Prism m T) where
  app x := (x.1.comp (tickAt i),x.1.comp (dup i),x.2)
  nat _ _ _ := rfl

structure Patch (r : Nat) (u₀ : Hom (Prism m V.obj) Z) (b₀ : Hom (tensor m T) Z) where
  app : ∀ {n k} (t : Delta n 1) (u : Delta n m), Above r t u → T.pt () k → Z.pt (key n) k
  nat : ∀ {n a k l} (e : Delta a n) (s : Delta l k) (t : Delta n 1) (u : Delta n m)
    (h : Above r t u) (x : T.pt () k),
    app (e.comp t) (e.comp u) (h.move e) (T.res () s x) = Z.res (op e) s (app t u h x)
  base : ∀ {n k} (u : Delta n m) (h) (x : T.pt () k), app (atTime 0 n) u h x = b₀.app (p := key n) (k := k) (u,x)
  wall : ∀ {n k} (t : Delta n 1) (u : Delta n m) (h) (x : V.obj.pt () k),
    app t u h x.val = u₀.app (p := key n) (k := k) (t,u,x)
  mark : ∀ (j : Fin (m+1)) (h) (x : T.pt () 0), Weak Z (app (Delta.ident 1) (stay j) h x)

variable {u₀ : Hom (Prism m V.obj) Z} {b₀ : Hom (tensor m T) Z}

def start (e : ∀ {n k} (u : Delta n m) (x : V.obj.pt () k),
    b₀.app (p := key n) (k := k) (u,x.val) = u₀.app (p := key n) (k := k) (atTime 0 n,u,x)) : Patch (m+1) u₀ b₀ where
  app {n k} _ u _ x := b₀.app (p := key n) (k := k) (u,x)
  nat a s _ u _ x := b₀.nat (op a) s (u,x)
  base _ _ _ := rfl
  wall t u h x := by
    have w : t = atTime 0 _ := by
      apply Delta.ext
      intro j
      have z := h j
      change t.app j = 0
      apply Fin.ext
      simp
      omega
    subst t
    exact e u x
  mark j h _ := by
    have e : m+1 ≤ j.val := h 1 rfl
    omega

def Patch.front (g : Patch (i.val+1) u₀ b₀) : Hom (tensor m T) Z where
  app x := g.app (x.1.comp (cutAt i)) x.1 ((cut_above i).move x.1) x.2
  nat b s x := g.nat b.1 s (x.1.comp (cutAt i)) x.1 ((cut_above i).move x.1) x.2

structure Cell (i : Fin (m+1)) (g : Patch (i.val+1) u₀ b₀) where
  hom : Hom (tensor (m+1) T) Z
  wall : ∀ {n k} (u : Delta n (m+1)) (x : V.obj.pt () k),
    hom.app (p := key n) (k := k) (u,x.val) = u₀.app (p := key n) (k := k) (u.comp (tickAt i),u.comp (dup i),x)
  prior : ∀ {n k} (u : Delta n m) (x : T.pt () k),
    hom.app (p := key n) (k := k) (u.comp (low i),x) = g.front.app (p := key n) (k := k) (u,x)
  marked : ∀ x : T.pt () 0, Weak Z (hom.app (Repeat.cross i,x))

end Tile

end MG

end
end WeakUnits.Rezk.Kan
