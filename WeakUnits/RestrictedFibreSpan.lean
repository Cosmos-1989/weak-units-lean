module
public import WeakUnits.HomotopyFibreOfConstants
public import WeakUnits.ConeHomotopyFibre

@[expose] public section

/-! # Restriction on the obstruction, the cone and their common path model -/
namespace WeakUnits.Bar.Diagram.Base
open Ordinary Pasting Fillers
variable {I J L : Category.{0,0}} {Z : Simp} {P : Diagram J}
    (A : Base P Z) (s : P.limit.obj 0) (F : Fun I J)

abbrev bridge := commonFibre s A.readCone (constants J Z)
abbrev toSection : Map (A.bridge s) A.limit.space :=
  (forgetPath s _ _).thenMap A.functionPullback.inv
abbrev toObstruction : Map (A.bridge s) (A.coneFibre s) := sendPath s _ _

theorem reindex_read :
    (P.restrict F).thenMap (A.reindex F).readCone =
      A.readCone.thenMap (Functions.pre (induced F) Z) := rfl

def onBridge : Map (A.bridge s) ((A.reindex F).bridge ((P.restrict F).app s)) :=
  Fork.onSquare (f := transportHead s (P.restrict F)) (g := identity Z)
    (h := Functions.pre (induced F) Z)
    (p := (finish s).thenMap A.readCone) (q := constants J Z)
    (fun _ => rfl) (fun _ => rfl)

def onObstruction :
    Map (A.coneFibre s) ((A.reindex F).coneFibre ((P.restrict F).app s)) :=
  toFibre (constant_square (induced F) (identity Z)) (A.readCone.app s)

theorem natural_section :
    (A.onBridge s F).thenMap ((A.reindex F).toSection ((P.restrict F).app s)) =
      (A.toSection s).thenMap (A.restrict F).map := rfl

theorem natural_obstruction :
    (A.onBridge s F).thenMap ((A.reindex F).toObstruction ((P.restrict F).app s)) =
      (A.toObstruction s).thenMap (A.onObstruction s F) := rfl

end WeakUnits.Bar.Diagram.Base
