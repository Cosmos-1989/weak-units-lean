module
public import WeakUnits.CoherentCone

@[expose] public section

/-! # Contractions of nerves from a cone on the identity or a categorical retraction -/
namespace WeakUnits.Bar
open Ordinary Pasting
variable {J K L : Category.{0,0}} {m n k : Nat}

open Theta.Site (simplexMap)
variable {X Y Z : Simp} {P Q R : Diagram J}

def fix (J : Category.{0,0}) (x : K.Obj) : Fun J K where
  obj _ := x
  map _ := K.one x
  one _ := rfl
  mul _ _ := (K.left _).symm

def Change.path {F G : Fun J K} (a : Change F G) :
    Homotopy (induced F) (induced G) :=
  ⟨a.switch,fun u p t => a.res p t u,a.start,a.finish⟩

structure Contracts (J : Category.{0,0}) where
  point : J.Obj
  eq : Homotopic (identity (nerve J)) (induced (fix J point))

namespace Contracts

def cone {x : J.Obj} {F : Fun J J} (a : Change (ident J) F) (b : Change (fix J x) F) :
    Contracts J :=
  ⟨x,(Homotopic.step a.path).trans (.symm (.step b.path))⟩

def retract (s : Contracts K) (F : Fun J K) (G : Fun K J) (a : Change (seq F G) (ident J)) :
    Contracts J where
  point := G.obj s.point
  eq := by
    have h : ((induced F).thenMap (induced (fix K s.point))).thenMap (induced G) =
        induced (fix J (G.obj s.point)) :=
      Map.ext fun p => String.ext (fun _ _ => rfl) (fun _ _ _ _ => heq_of_eq (G.one s.point))
    exact (Homotopic.step a.path).symm.trans
      (((s.eq.pre (induced F)).post (induced G)).trans (.of_eq h))

theorem constant (x : J.Obj) (p : String J n) :
    (induced (fix J x)).app p = String.const x n := rfl

end Contracts
end WeakUnits.Bar
