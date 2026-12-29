module
public import WeakUnits.DiagonalExponent
public import WeakUnits.DiagonalCoend
public import WeakUnits.SmallVerticalKan

@[expose] public section

/-! # The diagonal and its right adjoint in coordinates for simplicial spaces -/
namespace WeakUnits.Theta.Bisimplex
open Site Pasting
noncomputable section
namespace Total
variable {a b c k l m n : Nat} {X Y Z : Pre delta} {A B E K L S : Simp}

open Tamsamani Transfer
open Tamsamani.Coordinates (ordinal)
open Rezk.Kan (Fibrant)
open Rezk.Kan
open Enriched (asSpace)
open Embedding (diagonal horizontalOp)
variable {U V : Space.{0} 1}

def grid (X : Pre delta) : Space.{0} 1 where
  pt p s := (X.obj p.1).obj s
  res a t x := read X (ordinal a.1) (ordinal t) x
  ident x := read_id x
  comp a b s t x := read_comp X (ordinal a.1) (ordinal s) (ordinal b.1) (ordinal t) x

def along (i : Transform X Y) : Tamsamani.Hom (grid X) (grid Y) :=
  ⟨fun x => (i.val _).app x,fun a s x => read_map i (ordinal a.1) (ordinal s) x⟩

def lower (g : Tamsamani.Hom U (grid (box K))) : Tamsamani.Hom (diagonal U) (asSpace K) where
  app x := (g.app x).app (Arrow.ident _,Arrow.ident _)
  nat := by
    intro p q k l a s x
    exact (congrArg (fun t : ((box K).obj k).obj k => t.app (Arrow.ident k,Arrow.ident k))
      (g.nat (horizontalOp s) s x)).trans
        ((g.app x).natural (ordinal s) (Arrow.ident l,Arrow.ident l))

def raise (g : Tamsamani.Hom (diagonal U) (asSpace K)) : Tamsamani.Hom U (grid (box K)) where
  app x :=
    { app := fun {m} y => g.app (p := ()) (k := m) (U.res (horizontalOp (Coordinates.simplex y.1)) (Coordinates.simplex y.2) x)
      natural := fun {j _} a y =>
        (congrArg (fun v => g.app (p := ()) (k := j) v) (U.comp (horizontalOp (Coordinates.simplex a))
        (horizontalOp (Coordinates.simplex y.1)) (Coordinates.simplex a) (Coordinates.simplex y.2) x).symm).trans
          (g.nat () (Coordinates.simplex a) _) }
  nat := by
    intro p q k l i t x
    apply Map.ext
    intro m y
    exact congrArg (fun v => g.app (p := ()) (k := m) v)
      (U.comp (horizontalOp (Coordinates.simplex y.1)) i (Coordinates.simplex y.2) t x)

theorem raise_lower (g : Tamsamani.Hom U (grid (box K))) : raise (lower g) = g :=
  Tamsamani.Hom.ext fun x => Map.ext fun {m} y =>
    congrArg (fun t : ((box K).obj m).obj m => t.app (Arrow.ident m,Arrow.ident m))
      (g.nat (horizontalOp (Coordinates.simplex y.1)) (Coordinates.simplex y.2) x)

end Total
end
end WeakUnits.Theta.Bisimplex
