module
public import WeakUnits.CartesianChange

@[expose] public section

/-! # Composition and cancellation of fibre comparisons along diagram maps -/
namespace WeakUnits.Bar
open Ordinary Pasting
variable {J K L : Category.{0,0}} {m n k : Nat}

open Theta.Site (simplexMap)
variable {X Y Z : Simp} {P Q R : Diagram J}

namespace Diagram

namespace NatMap
variable (p : NatMap P Q) {x y z : J.Obj}

def cart (f : J.Hom x y) :=
  Pasting.Over.Cartesian (p.val y) (p.val x) (f := P.res f) (g := Q.res f) (p.natural f)

def atFibre (f : J.Hom x y) (v : (Q.obj y).obj 0) :=
  Pasting.Over.map (p.val y) (p.val x) (f := P.res f) (g := Q.res f)
    (p.natural f) (x := v) rfl

theorem compare {a : (Q.obj y).obj 0} {b : (Q.obj x).obj 0}
    {f : J.Hom x y} (e : (Q.res f).app a = b) :
    HEquiv (atFibre p f a) ↔ HEquiv (Pasting.Over.map (p.val y) (p.val x)
      (f := P.res f) (g := Q.res f) (p.natural f) e) := by
  subst b
  rfl

theorem composite (f : J.Hom x y) (g : J.Hom y z) (v : (Q.obj z).obj 0) :
    HEquiv (p.atFibre (J.mul f g) v) ↔
      HEquiv ((p.atFibre g v).thenMap (p.atFibre f ((Q.res g).app v))) := by
  rw [p.compare (Q.comp f g v).symm]
  exact iff_of_eq (congrArg HEquiv (Map.ext fun t => Subtype.ext (P.comp f g t.val).symm))

theorem cart_comp {f : J.Hom x y} {g : J.Hom y z} (a : p.cart f) (b : p.cart g) :
    p.cart (J.mul f g) :=
  fun v => (p.composite f g v).mpr ((b v).comp (a _))

theorem cancel {f : J.Hom x y} {g : J.Hom y z} (a : p.cart f) (b : p.cart (J.mul f g)) :
    p.cart g :=
  fun v => HEquiv.cancel_right (a _) ((p.composite f g v).mp (b v))

end NatMap

end Diagram
end WeakUnits.Bar
