module
public import WeakUnits.ReplacementEvaluation
public import WeakUnits.ParameterCoextension
public import WeakUnits.InjectiveTheory

@[expose] public section

/-! # A two-sided localization for the enriched evaluation at every simplex -/
namespace WeakUnits.Cells.Native.Globular
open Theta Theta.Site Theta.Strings Theta.Collapse.Wreath Theta.Positive
open Outer (CompleteSegal)
open Realization (Pointwise insert realize)
open Pasting (HEquiv Simp Map TrivialFibration simplex discrete)
open Rect.Multi (truncated)
noncomputable section
variable {n m k : Nat} {A B D : Model n}

namespace Replacement
open Parameters (Maps const compose)
open Pasting.Fork (first last)
variable {X : Replacement A} {Y : Replacement B} {Z : Replacement D}
open Ordinary (Relative RelFun Change Zigzag DiagramInverses)

theorem original_laws (n : Nat) : Rezk.WeakLaws (source n) where
  compose {a b c f g} u v := by
    apply (reflects _).mp
    rw [(realization n).mul]
    exact (Theory.model_laws _).compose ((realization n).weak f u) ((realization n).weak g v)
  cancel {a b c f g} u v := by
    apply (reflects _).mp
    have h := (realization n).weak _ v
    rw [(realization n).mul] at h
    exact (Theory.model_laws _).cancel ((realization n).weak g u) h

theorem laws (n m : Nat) : Rezk.WeakLaws (category n m) where
  compose {_ _ _ f g} u v := (original_laws n).compose (f := f.fst) (g := g.fst) u v
  cancel {_ _ _ f g} u v := (original_laws n).cancel (f := f.fst) (g := g.fst) u v

theorem ids (n m : Nat) : Rezk.Kan.MG.Ids (category n m) :=
  fun X => identities n X.1

theorem projection (n m : Nat) :
    Ordinary.LocalizedInverses (down n m) (includeModel n m) :=
  (inverse n m).localize_both (laws _ _) (original_laws _) (ids _ _) (identities _)

def recover (m : Nat) : RelFun (frames 4 m) (category 4 m) :=
  ((Parameters.expand (Theory.truncated 4) m).follow fromTheta).follow (includeModel 4 m)

theorem diagrams (m : Nat) : DiagramInverses (evaluate 4 m) (recover m) := by
  have h := ((inverse 4 m).comp theta_diagrams).comp (Parameters.paired (Theory.truncated 4) m)
  have w := Zigzag.step (compare 4 m)
  exact ⟨fun _ u => .join (h.1 _ u) (((w.post (recover m)).pre u)),
    .join h.2 (w.pre (recover m))⟩

theorem localization (m : Nat) :
    Ordinary.LocalizedInverses (evaluate 4 m) (recover m) :=
  (diagrams m).localize_both (laws _ _) (Parameters.laws _ _) (ids _ _) (Parameters.ids _ _)

end Replacement
end
end WeakUnits.Cells.Native.Globular
