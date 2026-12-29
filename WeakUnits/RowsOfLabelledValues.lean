module
public import WeakUnits.SumOfLabelledValues

@[expose] public section

/-! # All operators and labels on an assembled diagram -/
namespace WeakUnits.Theta.Bisimplex.Total.Families
open Pasting
open Ordinary (Relative RelFun Zigzag DiagramInverses LocalizedInverses)
noncomputable section
variable {C : Cat} {J : Relative.{1,0}} {S T U : Simp} {i j k : C.Obj} {m n : Nat}
variable {B : Bases J C}
namespace Labels
variable {X Y Z : Pre C}

variable (D : Values X)

theorem move_comp_left {l d} (a : C.hom i j) (u : Arrow l m) (v : Arrow m n)
    (t : (sum D j n).obj d) :
    (move D (C.unit i) u).app ((move D a v).app t) = (move D a (u.comp v)).app t :=
  (move_comp D _ _ _ _ _).trans (congrArg (fun b => (move D b (u.comp v)).app t) (C.left a))

theorem move_comp_right {l d} (a : C.hom i j) (u : Arrow l m) (v : Arrow m n)
    (t : (sum D j n).obj d) :
    (move D a u).app ((move D (C.unit j) v).app t) = (move D a (u.comp v)).app t :=
  (move_comp D _ _ _ _ _).trans (congrArg (fun b => (move D b (u.comp v)).app t) (C.right a))

def rows : Indexed.Target (shape C) delta where
  obj i :=
    { obj := sum D i
      act := move D (C.unit i)
      ident := move_unit D
      comp u v := move_comp_left D _ u v }
  res a :=
    { val := fun n => move D a (Arrow.ident n)
      natural := fun u t => (move_comp_right D _ _ _ t).trans (move_comp_left D a u (Arrow.ident _) t).symm }
  one t := move_unit D t
  mul a b t := move_comp D a b _ _ t

def names (i : C.Obj) : Transform ((rows D).obj i) (base (X.obj i)) where
  val _ := ⟨Sigma.fst,fun _ _ => rfl⟩
  natural _ _ := X.ident _

theorem names_over (a : C.hom i j) : ((rows D).res a).thenMap (names D i) =
    (names D j).thenMap (baseMap (X.act a)) :=
  Transform.ext fun _ _ t => congrArg (X.act a).app ((X.obj j).ident t.1)

def raw (p : J.Obj) (F : Values (B.obj p)) :
    IndexedFamily B (fun _ => True) where
  parameter := p
  rows := rows F
  proj := names F
  over := names_over F
  good _ := trivial

end Labels
end
end WeakUnits.Theta.Bisimplex.Total.Families
