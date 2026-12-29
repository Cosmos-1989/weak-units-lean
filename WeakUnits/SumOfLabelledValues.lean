module
public import WeakUnits.AssembleNaturalMaps

@[expose] public section

/-! # Simultaneous assembly in the presheaf and simplex directions -/
namespace WeakUnits.Theta.Bisimplex.Total.Families
open Pasting
open Ordinary (Relative RelFun Zigzag DiagramInverses LocalizedInverses)
noncomputable section
variable {C : Cat} {J : Relative.{1,0}} {S T U : Simp} {i j k : C.Obj} {m n : Nat}
variable {B : Bases J C}
namespace Labels
variable {X Y Z : Pre C}

variable (D : Values X)

abbrev sum (i : C.Obj) (m : Nat) :=
  Pasting.Families.sum fun x : (X.obj i).obj m => D.obj ⟨i,m,x⟩

def transfer (a : C.hom i j) (u : Arrow m n) {x : (X.obj j).obj n} {y : (X.obj i).obj m}
    (e : pull X a u x = y) := D.res (a := ⟨i,m,y⟩) (b := ⟨j,n,x⟩) ⟨a,u,e⟩

def move (a : C.hom i j) (u : Arrow m n) : Map (sum D j n) (sum D i m) where
  app t := ⟨pull X a u t.1,(transfer D a u (x := t.1) rfl).app t.2⟩
  natural v t := congrArg (Sigma.mk (pull X a u t.1))
    ((transfer D a u (x := t.1) rfl).natural v t.2)

theorem move_to {l} (a : C.hom i j) (u : Arrow m n) {x : (X.obj j).obj n}
    {y : (X.obj i).obj m} (e : pull X a u x = y) (t : (D.obj ⟨j,n,x⟩).obj l) :
    (move D a u).app (m := l) ⟨x,t⟩ = ⟨y,(transfer D a u e).app t⟩ := by
  cases e
  rfl

theorem move_unit {l} (t : (sum D i n).obj l) :
    (move D (C.unit i) (Arrow.ident n)).app t = t :=
  (move_to D _ _ (pull_unit t.1) t.2).trans
    (congrArg (Sigma.mk t.1) (D.unit (a := ⟨i,n,t.1⟩) t.2))

theorem move_comp {l d} (a : C.hom i j) (b : C.hom j k) (u : Arrow l m) (v : Arrow m n)
    (t : (sum D k n).obj d) :
    (move D a u).app ((move D b v).app t) = (move D (C.mul a b) (u.comp v)).app t := by
  let x := pull X b v t.1
  let y := pull X a u x
  have h := D.comp (a := ⟨i,l,y⟩) (b := ⟨j,m,x⟩) (c := ⟨k,n,t.1⟩) ⟨a,u,rfl⟩ ⟨b,v,rfl⟩ t.2
  exact (congrArg (Sigma.mk y) h).trans (move_to D _ _ (pull_mul a b u v t.1).symm t.2).symm

end Labels
end
end WeakUnits.Theta.Bisimplex.Total.Families
