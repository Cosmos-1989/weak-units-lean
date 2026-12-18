module
public import WeakUnits.PathFibre

@[expose] public section

/-! # Lifting paths in a fibration over a chosen path in the base -/
namespace WeakUnits.Pasting
open Theta (times)
open Cylinder (const)
variable {K L X Y Z : Simp} {U V W : Sub K} {n m k : Nat}

variable {A B C D : Simp}
open Theta.Site (simplexMap)

namespace PathObject
open Track

open Arc (fibre)
variable (p : Map X Y)

theorem evaluate (i : Fin 2) (t : (path X).obj n) :
    p.app ((ev X i).app t) = (ev Y i).app ((paths p).app t) := rfl

def endOn {z : (path Y).obj 0} {y : Y.obj 0} (i : Fin 2) (h : (ev Y i).app z = y) :=
  Over.map (paths p) p (evaluate p i) h

theorem end_equiv (k : KanFibration p) {z : (path Y).obj 0} {y : Y.obj 0}
    (i : Fin 2) (h : (ev Y i).app z = y) : HEquiv (endOn p i h) :=
  HEquiv.of_trivial (Over.trivial _ _ _ _ (corner_trivial k i))


end PathObject
end WeakUnits.Pasting
