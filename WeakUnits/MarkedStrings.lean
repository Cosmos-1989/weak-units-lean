module
public import WeakUnits.ConstantResolution
public import WeakUnits.ComponentRestrictions

@[expose] public section

/-! # The horizontal resolution using only equivalence strings -/
namespace WeakUnits.Rezk.Kan
open Tamsamani Transfer
noncomputable section
open Classical
universe u v w z
namespace MG
variable {m n k l a b c : Nat} {p q r : Shape 1}
variable {T : Space.{u} 2} {U : Space.{v} 2} {Z : Space.{w} 1} {W : Space.{z} 1}
open Axis
abbrev edge : Shape 1 := (1,())
abbrev obj : Shape 1 := (0,())

def identity (Z : Space.{w} 1) (x : Z.pt obj 0) : Z.pt edge 0 :=
  Z.res (Delta.drop 1,()) (Delta.ident 0) x

/-- The union of components of degenerate edges. In a complete Segal
    space these are exactly the equivalences. -/
def Weak (Z : Space.{w} 1) (x : Z.pt edge 0) :=
  ∃ y, cls Z x = cls Z (identity Z y)

theorem Weak.move {x y : Z.pt edge 0} (h : Weak Z x) (e : cls Z x = cls Z y) :
    Weak Z y := by
  obtain ⟨a,t⟩ := h
  exact ⟨a,e.symm.trans t⟩

theorem Weak.map {x : Z.pt edge 0} (h : Weak Z x) (f : Hom Z W) :
    Weak W (f.app x) := by
  obtain ⟨a,t⟩ := h
  have v : f.app (identity Z a) = identity W (f.app a) :=
    f.nat (show Op edge obj from (Delta.drop 1,())) (Delta.ident 0) a
  exact ⟨f.app a,(congrArg (pcMap f edge) t).trans
    (congrArg (cls W) v)⟩

def stay (i : Fin (k+1)) : Delta 1 k := (Delta.drop 1).comp (Delta.point i)

def means (f : (resolution hor Z).pt (cons n p) k) (e : Delta 1 n) (i : Fin (p.1+1))
    (j : Fin (k+1)) : Z.pt edge 0 :=
  f.app (e,(stay i,()),Delta.point j)

def Marked (f : (resolution hor Z).pt (cons n p) k) :=
  ∀ e i j, Weak Z (means f e i j)

def arrows (Z : Space.{w} 1) : Part (resolution hor Z) where
  has x := Marked x
  stable u s _ h := fun e i j => h (e.comp u.1) (u.2.1.app i) (s.app j)

theorem by_one (f : (resolution hor Z).pt (cons n p) k) (j : Fin (k+1))
    (h : ∀ e i, Weak Z (means f e i j)) : Marked f := by
  intro e i t
  let x : (prod (block hor n) (simplex p k)).pt edge k := (e,(stay i,()),Delta.ident k)
  have u (l) : means f e i l = atVertex Z l (f.app x) :=
    f.nat (Op.ident edge) (Delta.point l) x
  exact (h e i).move ((congrArg (cls Z) (u j)).trans
    ((same_class _ _ _).trans (congrArg (cls Z) (u t).symm)))

theorem closed (Z : Space.{w} 1) : Closed (arrows Z) :=
  fun s x h => by_one x (s.app 0) (fun e i => h e i 0)

abbrev horizontal (Z : Space.{w} 1) : Space.{w} 2 := (arrows Z).obj

theorem horizontal_fibrant (h : Fibrant Z) : Fibrant (horizontal Z) :=
  Closed.fibrant (closed Z) (fibrant hor h)

def constant (Z : Space.{w} 1) : Hom (fixed Z) (horizontal Z) :=
  land (insert hor Z) (by
    intro p k x _ i j
    exact ⟨Z.res (Delta.point i,()) (Delta.point j) x,
      congrArg (cls Z) (Z.comp (p := edge) (q := obj) (Delta.drop 1,()) (Delta.point i,()) (Delta.ident 0)
        (Delta.point j) x).symm⟩)

end MG

end
end WeakUnits.Rezk.Kan
