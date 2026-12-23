module
public import WeakUnits.ColumnProducts
public import WeakUnits.OrderedSplits

@[expose] public section

/-! # Product compatibility descends to named homs -/
namespace WeakUnits.Theta.Positive
open Site Strings Collapse.Wreath
open Disks (globes)
open Realization (realize insert send Pointwise)
open Outer (CompleteSegal ob)
open Outer.Action (atPair hom)
open Outer.DK (sends onHomAt)
open Pasting (HEquiv)
open Assembly (pairMarks)
noncomputable section
namespace NamedColumn
variable {n : Nat} {P Q R : Space (site (n+1))} {X Y Z : Space (site n)}
  {M : Marking (globes (n+1)) P} {N : Marking (globes (n+1)) Q} {H : Marking (globes (n+1)) R}
  {A : Marking (globes n) X} {B : Marking (globes n) Y} {D : Marking (globes n) Z}
  {a b : (P.obj (theta (n+1)).pt).obj 0} {c d : (Q.obj (theta (n+1)).pt).obj 0}

open Selector (Compatible first second)

variable (U : Column M a b A) (W : Column N c d B)


def homPair : Transform (realize (pairMarks A B)) ((room M a b).prod (room N c d)) :=
  ((send (first A B)).thenMap U.lift).pair ((send (second A B)).thenMap W.lift)

theorem homPair_equiv (u : U.Good) (v : W.Good) (k : Compatible A B) :
    Pointwise (homPair U W) := by
  intro t
  have x := Pasting.Coordinates.onBase_equiv (u t) ((realize B).obj t)
  have y := Pasting.Coordinates.onBase_equiv (v t) ((room M a b).obj t)
  exact (k.pair t).comp ((x.comp (.of_iso (Pasting.Translation.exchange _ _))).comp
    (y.comp (.of_iso (Pasting.Translation.exchange _ _))))

theorem compare :
    (insert (pairMarks A B)).seq
      (arrow (site n) ((pair U W).lift.thenMap (project M N a b c d))) =
    (insert (pairMarks A B)).seq (arrow (site n) (homPair U W)) := by
  have l := square (pair U W) U (first M N) (first A B) rfl rfl (fun _ _ _ => rfl)
  have r := square (pair U W) W (second M N) (second A B) rfl rfl (fun _ _ _ => rfl)
  apply Mor.ext
  intro t m v
  exact Prod.ext
    (congrArg (fun q : Mor (X.prod Y) (restrict (site n) (room M a b)) =>
      (q.val t).app (m := m) v) l)
    (congrArg (fun q : Mor (X.prod Y) (restrict (site n) (room N c d)) =>
      (q.val t).app (m := m) v) r)

theorem pair_good (u : U.Good) (v : W.Good) (g : Compatible M N) (k : Compatible A B) :
    (pair U W).Good := by
  have comp := Assembly.binary_complete (complete M a b) (complete N c d)
  obtain ⟨t,l,r,_⟩ := Realization.unique (pairMarks A B) comp (compare U W)
  have w := Realization.at_shape (a := (pair U W).lift.thenMap (project M N a b c d))
    (b := homPair U W) (Quotient.sound (Components.Path.step ⟨t,l,r⟩))
  exact fun z => HEquiv.cancel_right (project_equiv g a b c d z)
    (HEquiv.transport (w z).symm (homPair_equiv U W u v k z))

end NamedColumn
end
end WeakUnits.Theta.Positive
