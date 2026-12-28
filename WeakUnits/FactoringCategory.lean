module
public import WeakUnits.Ordinary

@[expose] public section

/-! # The opposite of the twisted arrow category -/

namespace WeakUnits.Ordinary
namespace Factoring
variable {J : Category.{0,0}}

structure Arrow (J : Category.{0,0}) where
  dom : J.Obj
  cod : J.Obj
  val : J.Hom dom cod

/-- A morphism from the longer composite to the arrow in the middle.
This orientation permits the use of contravariant bar diagrams. -/
structure Cut (x y : Arrow J) where
  first : J.Hom x.dom y.dom
  last : J.Hom y.cod x.cod
  eqn : x.val = J.mul (J.mul first y.val) last

variable {x y z : Arrow J}

theorem Cut.ext {p q : Cut x y} (h : p.first = q.first) (k : p.last = q.last) :
    p = q := by
  cases p; cases q; congr

def refl (x : Arrow J) : Cut x x where
  first := J.one _
  last := J.one _
  eqn := by rw [J.left,J.right]

def Cut.comp (a : Cut x y) (b : Cut y z) : Cut x z where
  first := J.mul a.first b.first
  last := J.mul b.last a.last
  eqn := by rw [a.eqn,b.eqn]; simp only [J.assoc]

def cat (J : Category.{0,0}) : Category.{0,0} where
  Obj := Arrow J
  Hom := Cut
  one := refl
  mul := Cut.comp
  left _ := Cut.ext (J.left _) (J.right _)
  right _ := Cut.ext (J.right _) (J.left _)
  assoc _ _ _ := Cut.ext (J.assoc _ _ _) (J.assoc _ _ _).symm

def idAt (x : J.Obj) : Arrow J := ⟨x,x,J.one x⟩

def fromLeft (x : Arrow J) : Cut x (idAt x.dom) :=
  ⟨J.one _,x.val,by change x.val = J.mul (J.mul (J.one _) (J.one _)) x.val; rw [J.left,J.left]⟩

def fromRight (x : Arrow J) : Cut x (idAt x.cod) :=
  ⟨x.val,J.one _,by change x.val = J.mul (J.mul x.val (J.one _)) (J.one _); rw [J.right,J.right]⟩

end Factoring
end WeakUnits.Ordinary
