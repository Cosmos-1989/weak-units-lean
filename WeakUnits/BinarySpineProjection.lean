module
public import WeakUnits.FixedSegalMap
public import WeakUnits.LocalizedHoms
public import WeakUnits.ChainSegments

@[expose] public section

/-! # The projection from triangles with fixed vertices to pairs of arrows -/

namespace WeakUnits.Rezk.Kan.MG.Triangle
open Tamsamani Transfer
noncomputable section
universe u v w z
variable {X Y : Space.{1} 1} {x y t : Object X} {x' y' t' : Object Y}
  {K : Space.{u} 0} {L : Space.{v} 0}

def triple (x y t : Object X) : Tuple X 2 :=
  fun i => if i.val = 0 then x else if i.val = 1 then y else t

abbrev diagram (x y t : Object X) := fibre X (triple x y t)
abbrev sides (x y t : Object X) := prod (fixedHom X x y) (fixedHom X y t)

def side (a : Tuple X 2) (i j : Fin 3) (h : i ≤ j) :
    Hom (fibre X a) (fixedHom X (a i) (a j)) where
  app u := ⟨((fibreMap X a (Delta.edge i j h)).app u).val,by
    intro w
    rcases two w with rfl|rfl
    · exact ((fibreMap X a (Delta.edge i j h)).app u).property 0
    exact ((fibreMap X a (Delta.edge i j h)).app u).property 1⟩
  nat b s u := by
    have e := congrArg Subtype.val ((fibreMap X a (Delta.edge i j h)).nat b s u)
    exact Subtype.ext e

def spine (x y t : Object X) : Hom (diagram x y t) (sides x y t) where
  app u := ((side (triple x y t) 0 1 (by decide)).app u,
    (side (triple x y t) 1 2 (by decide)).app u)
  nat b s u := Prod.ext ((side _ 0 1 (by decide)).nat b s u) ((side _ 1 2 (by decide)).nat b s u)

def long (x y t : Object X) : Hom (diagram x y t) (fixedHom X x t) :=
  side (triple x y t) 0 2 (by decide)

def first (x y t : Object X) : Hom (fixedHom X x y) (edgeFibre (triple x y t) 0) where
  app u := ⟨u.val,by
    intro w
    rcases two w with rfl|rfl
    · exact u.property 0
    exact u.property 1⟩
  nat _ _ _ := rfl

def last (x y t : Object X) : Hom (fixedHom X y t) (edgeFibre (triple x y t) 1) where
  app u := ⟨u.val,by
    intro w
    rcases two w with rfl|rfl
    · exact u.property 0
    exact u.property 1⟩
  nat _ _ _ := rfl

def pack (x y t : Object X) : Hom (sides x y t) (FixedSpine.edges (triple x y t)) where
  app u i := if h : i = 0 then h ▸ (first x y t).app u.1
    else (show i = 1 by omega) ▸ (last x y t).app u.2
  nat := by
    intro p q k l b s u
    funext i
    rcases two i with rfl|rfl <;> rfl

end
end WeakUnits.Rezk.Kan.MG.Triangle
