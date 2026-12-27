module
public import WeakUnits.DiagonalBase
public import WeakUnits.DiagonalRetraction

@[expose] public section

/-! # Turning the vertical coordinate into a second diagram direction -/

namespace WeakUnits.Rezk.Kan
open Tamsamani Transfer
noncomputable section
universe u v
variable {m n k l r : Nat}

namespace Embedding
open MG (Comparison Weak)
open MG.Axis (hor ver)
variable {K L : Space.{1} 0} {A B : Space.{1} 1}

/-- The vertical diagonal is the original object. The horizontal
diagonal is its ordinary diagonal, discrete in the remaining direction. -/
def tilt (A : Space.{1} 1) : Space.{1} 2 where
  pt p _ := A.pt p.2 p.1
  res b _ x := A.res b.2 b.1 x
  ident x := A.ident x
  comp i j _ _ x := A.comp i.2 j.2 i.1 j.1 x

def turn (c : Comparison B) (f : Hom A B) : Hom (sheet (diagonal A)) B :=
  c.across (T := tilt A) f

def bottom (A : Space.{1} 1) : Hom (sheet (front A)) A :=
  MG.start ver (tilt A)

def sheets (f : Hom K L) : Hom (sheet K) (sheet L) :=
  ⟨fun {p _} x => f.app (p := ()) (k := p.1) x,fun a _ x => f.nat () a.1 x⟩

theorem turn_start (c : Comparison B) (f : Hom A B) :
    (sheets (includeRow A)).comp (turn c f) = (bottom A).comp f :=
  c.start (T := tilt A) f

theorem turn_injective (c : Comparison B) {f g : Hom A B}
    (h : Homotopic (turn c f) (turn c g)) : Homotopic f g :=
  c.reflect (T := tilt A) h

def raised (z : A.pt (0,()) 1) : (diagonal A).pt () 1 :=
  A.res (horizontalOp (Delta.drop 1)) (Delta.ident _) z

theorem turn_surjective (c : Comparison B) (g : Hom (sheet (diagonal A)) B)
    (h : ∀ z : A.pt (0,()) 1, Weak B (g.app (p := (1,())) (k := 0) (raised (A := A) z))) :
    ∃ f : Hom A B, Homotopic (turn c f) g := by
  apply c.lift (T := tilt A) g
  intro p k x e i j
  let z := A.res (horizontalOp (Delta.point i)) e x
  refine (congrArg (fun y => Weak B (g.app (p := (1,())) (k := 0) y)) ?_).mp (h z)
  exact A.comp (horizontalOp (Delta.drop 1)) (horizontalOp (Delta.point i))
    (Delta.ident 1) e x

end Embedding
end
end WeakUnits.Rezk.Kan
