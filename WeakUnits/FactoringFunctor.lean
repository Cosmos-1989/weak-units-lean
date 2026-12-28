module
public import WeakUnits.FactoringCategory
public import WeakUnits.OrdinaryNerve

@[expose] public section

/-! # Functoriality of decompositions and mixed-universe diagram restriction -/

namespace WeakUnits.Ordinary
namespace Factoring
variable {J : Category.{0,0}}

variable {I K : Category.{0,0}} (F : Fun I J)

def arrow (x : Arrow I) : Arrow J := ⟨F.obj x.dom,F.obj x.cod,F.map x.val⟩

def image {x y : Arrow I} (s : Cut x y) : Cut (arrow F x) (arrow F y) where
  first := F.map s.first
  last := F.map s.last
  eqn := by
    change F.map x.val = J.mul (J.mul (F.map s.first) (F.map y.val)) (F.map s.last)
    rw [s.eqn,F.mul,F.mul]

def map : Fun (cat I) (cat J) where
  obj := arrow F
  map := image F
  one _ := Cut.ext (F.one _) (F.one _)
  mul _ _ := Cut.ext (F.mul _ _) (F.mul _ _)

theorem map_id : map (Bar.ident J) = Bar.ident (cat J) := rfl

theorem map_comp (G : Fun J K) : map (Bar.seq F G) = Bar.seq (map F) (map G) := rfl

def along {C : Category.{1,0}} (P : Fun J C) : Fun I C where
  obj x := P.obj (F.obj x)
  map f := P.map (F.map f)
  one _ := by rw [F.one,P.one]
  mul _ _ := by rw [F.mul,P.mul]

end Factoring
end WeakUnits.Ordinary
