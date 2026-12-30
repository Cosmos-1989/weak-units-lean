module
public import WeakUnits.ConeHomotopyFibre
public import WeakUnits.BasedFibreTransport
public import WeakUnits.NerveComponents

@[expose] public section

/-! # Homotopy fibre of constant functions at a specified nerve map -/
namespace WeakUnits.Bar.Diagram.Base
open Ordinary Pasting Fillers
variable {J : Category.{0,0}} {Z : Simp} {P : Diagram J} (A : Base P Z)
variable {I : Category.{0,0}} {Y : Simp}
    (d : Map (nerve I) (nerve J)) (f : Map Z Y)

def named (m : Map (nerve J) Z) : (functions (nerve J) Z).obj 0 :=
  (functionsIso J Z).to.app (asCone m)

abbrev fibreOfConstants (m : Map (nerve J) Z) :=
  obstruction (constants J Z) (named m)

theorem constant_square {n} (z : Z.obj n) :
    (constants I Y).app (f.app z) =
      (Functions.change d f).app ((constants J Z).app z) :=
  Map.ext fun t => (f.natural t.2 z).symm

theorem named_square (m : Map (nerve J) Z) :
    (Functions.change d f).app (named m) = named ((d.thenMap m).thenMap f) := rfl

def compareConstants (m : Map (nerve J) Z) :
    Map (fibreOfConstants m) (fibreOfConstants ((d.thenMap m).thenMap f)) :=
  toFibre (constant_square d f) (named m)

theorem compareConstants_equiv (m : Map (nerve J) Z) (k : KanObject Z)
    (l : KanObject Y) (a : HEquiv d) (b : HEquiv f) :
    HEquiv (compareConstants d f m) :=
  toFibre_equiv (constant_square d f) (named m) k l
    (Functions.object k) (Functions.object l) b
    ((Functions.equiv a Z).comp (Functions.post_equiv _ b))

theorem named_readCone (s : P.limit.obj 0) :
    named (asMap (A.projMap.onLimit.app s)) = A.readCone.app s :=
  congrArg (functionsIso J Z).to.app (asCone_map _)

end WeakUnits.Bar.Diagram.Base
