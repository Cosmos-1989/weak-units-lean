module
public import WeakUnits.PointResolutionSpan
public import WeakUnits.NerveObstruction

@[expose] public section

/-! # The actual function complex and the inclusion of constants in the based limit -/
namespace WeakUnits.Bar.Diagram.Base
open Ordinary Pasting Fillers
variable {J : Category.{0,0}} {Z : Simp} {P : Diagram J} (A : Base P Z)

def constants (J : Category.{0,0}) (Z : Simp) : Map Z (functions (nerve J) Z) :=
  (uniform J Z).thenMap (functionsIso J Z).to

def readCone : Map P.limit (functions (nerve J) Z) :=
  A.projMap.onLimit.thenMap (functionsIso J Z).to

theorem constants_apply {n m} (x : Z.obj n) (p : String J m) (u : Arrow m n) :
    ((constants J Z).app x).app (p,u) = Z.act u x := rfl

theorem readCone_apply {n m} (c : P.limit.obj n) (p : String J m) (u : Arrow m n) :
    (A.readCone.app c).app (p,u) = (A.proj p.first).app (c.val p u) := rfl

theorem readCone_kan (f : ∀ j, KanFibration (A.proj j)) : KanFibration A.readCone :=
  NatMap.kan_seq (A.projMap.kan f) (TrivialFibration.kan (functionsIso J Z).trivial)

def functionPullback : SimpIso A.limit.space (Fork.obj A.readCone (constants J Z)) where
  to := Fork.pair A.underlying A.limit.proj (fun t => Map.ext fun x => t.constant x.1 x.2)
  inv :=
    { app := fun t => ⟨t.snd,t.fst,fun p u =>
        congrArg (fun f : (functions (nerve J) Z).obj _ => f.app (p,u)) t.meet⟩
      natural := fun _ _ => rfl }
  left _ := rfl
  right _ := rfl

end WeakUnits.Bar.Diagram.Base
