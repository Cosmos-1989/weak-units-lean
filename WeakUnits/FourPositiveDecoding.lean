module
public import WeakUnits.DefinitionSevenTowers
public import WeakUnits.MarkedStrictFunctors

@[expose] public section

/-! # Recovering the entire strict four-functor before imposing unit conditions -/
namespace WeakUnits.Cells.DefinitionSeven
open Ordinary (Relative RelFun DiagramInverses)
open Native.FourNerve
open Recursive
noncomputable section
open Native
open Rewriting.Construction.Tower.Replacement (withHoms)
open Rezk.Kan (RelativeIso)
open Theta.Positive
namespace Decode
variable {A B C : Four.{0}}
def strictMap (u : Mor (nerve A) (nerve B)) : StrictMap A B :=
  flatten (Decoding.decode (X := tower A) (Y := tower B) u)

theorem onNerve_strictMap (u : Mor (nerve A) (nerve B)) : onNerve (strictMap u) = u := by
  unfold strictMap
  rw [← on_tower,strict_flatten]
  exact Decoding.encode_decode (X := tower A) (Y := tower B) u

theorem strictMap_onNerve (f : StrictMap A B) : strictMap (onNerve f) = f :=
  congrArg flatten (Decoding.decode_encode (X := tower A) (Y := tower B) (strict f))

theorem eq_iff (f : StrictMap A B) (u : Mor (nerve A) (nerve B)) :
    onNerve f = u ↔ f = strictMap u :=
  ⟨fun e => (strictMap_onNerve f).symm.trans (congrArg strictMap e),
   fun e => (congrArg onNerve e).trans (onNerve_strictMap u)⟩

theorem faithful : Function.Injective (onNerve (U := A) (V := B)) :=
  fun f g e => ((eq_iff f _).mp e).trans (strictMap_onNerve g)

theorem lifts (u : Mor (nerve A) (nerve B)) :
    ∃ f : StrictMap A B, onNerve f = u ∧ ∀ g, onNerve g = u → g = f :=
  ⟨strictMap u,onNerve_strictMap u,fun g => (eq_iff g u).mp⟩

end Decode
end
end WeakUnits.Cells.DefinitionSeven
