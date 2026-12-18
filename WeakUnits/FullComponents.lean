module
public import WeakUnits.FibreDeformation

@[expose] public section

/-! # Restricting completeness to unions of components -/
namespace WeakUnits.Pasting
open Theta (times)
open Cylinder (const)
variable {K L X Y Z : Simp} {U V W : Sub K} {n m k : Nat}

variable {A B C D : Simp}
open Theta.Site (simplexMap)

open Track
namespace Degeneracy
variable {d : Map Y X} {p : Map X Z} {r : Map X Y} {e : Map B A} {s : Map A B}
    {i : Map A X} {j : Map B Y}

def Deform.components (H : Deform d r p) : Deform d r X.quotient where
  run := H.run
  start := H.start
  finish := H.finish
  fixed := H.fixed
  still x a t := (at_start H.run x a t).trans
    (((at_start H.run x a (const 1 _)).symm).trans (congrArg X.quotient.app (H.finish x a)))

theorem test_components (w : Full i X.quotient) (sq : Square i j d r e s)
    (k : OverBase d r p) :
    Vertical.Anodyne (inside e.range e.saturation) ∧
    ∀ {n} (t : A.obj n), e.saturation.has t ↔ d.saturation.has (i.app t) :=
  (deform k).elim (fun H => test_of_deform w sq H.components)
end Degeneracy
end WeakUnits.Pasting
