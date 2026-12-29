module
public import WeakUnits.ChosenReplacements

@[expose] public section

/-! # Simplicial strings of lifts over one choice of realization per object -/
namespace WeakUnits.Cells.Native.Globular.Replacement
open Theta Theta.Site Theta.Positive
open Rect.Multi (truncated)
open Rezk.Kan
open Tamsamani Transfer
open Ordinary (Relative RelFun Change)
noncomputable section
variable {n m k l : Nat} {A B D : Model n}

namespace Chosen

variable (R : Choice n)

def strings : Tamsamani.Space.{1} 1 where
  pt p k := MG.Chain (arrows R k) p.1
  res {p _ _ _} i s x := (MG.onOrdinary (operator R s)).app (p := p) (k := 0) (x.pull i.1)
  ident _ := rfl
  comp _ _ _ _ _ := rfl

def forgetAll : Tamsamani.Hom (strings R) (MG.ordinary (source n)) where
  app {p k} x := (MG.onOrdinary (drop R k)).app (p := p) (k := k) x
  nat _ _ _ := rfl

def value : Tamsamani.Hom (strings R) (Enriched.strings (truncated n).contains) where
  app {p k} x := (MG.onOrdinary (eval R k)).app (p := p) (k := k) x
  nat _ _ _ := rfl

abbrev display := (value R).comp (Enriched.includeStrings (truncated n).contains)

abbrev projection := (forgetAll R).comp (MG.includeNerve (identities n))

abbrev ordinaryAction := (Rezk.nerveMap (realization n)).comp
  (Enriched.liftNerve (truncated n).contains)

theorem strict_square :
    (projection R).comp (ordinaryAction (n := n)) =
      (((forgetAll R).comp (MG.onOrdinary (realization n))).comp
        (Enriched.liftOrdinary (truncated n).contains)).comp
          (Enriched.includeStrings (truncated n).contains) := rfl

end Chosen
end
end WeakUnits.Cells.Native.Globular.Replacement
