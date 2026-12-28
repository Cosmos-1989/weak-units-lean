module
public import WeakUnits.LocalizationLabels
public import WeakUnits.EndRestrictionLaws

@[expose] public section

/-! # Simplicial actions on marked positive and pure labellings -/

namespace WeakUnits.Rezk.Kan.Enriched.Labels
open Theta Theta.Site Theta.Positive Theta.Strings Theta.Collapse.Wreath
open Disks (globes)
open PureSite (incl down includeStrict)
open Basis (asHom)
noncomputable section
variable {n : Nat} {P Q : Positive.Space (site n)}
    {A : Marking (globes n) P} {D : Marking (globes n) Q}
    {T U : Pre (theta n)}

def pullPure (a : Marking.Hom A D) : Marking.Hom (PureSite.marking A) (PureSite.marking D) :=
  ⟨a.map.pull (PureSite.incl n),a.keep⟩

theorem include_before (a : Marking.Hom A D) (T : Pre (theta n)) :
    (a.pre T).thenMap (includeStrict A T) =
      (includeStrict D T).thenMap (a.before T) := rfl

theorem include_after (A : Marking (globes n) P) (g : Transform T U) :
    (A.post g).thenMap (includeStrict A U) =
      (includeStrict A T).thenMap (A.after g) :=
  Pasting.Map.ext fun r => Subtype.ext (congrArg (fun p => Pasting.Map.app p r.val)
    (Ran.coherent_target (Ran.identical (site n)) P (Positive.arrow (site n) g)))

theorem down_before (a : Marking.Hom A D) (T : Pre (theta n)) :
    (a.before T).thenMap (down A T) =
      (down D T).thenMap ((pullPure a).before (T.pull (PureSite.incl n).toFun)) :=
  Pasting.Map.ext fun r => Subtype.ext (congrArg (fun p => Pasting.Map.app p r.val)
    (Ran.res_source (PureSite.incl n) a.map (Positive.restrict (site n) T)))

theorem down_after (A : Marking (globes n) P) (g : Transform T U) :
    (A.after g).thenMap (down A U) =
      (down A T).thenMap ((PureSite.marking A).after (g.pull (PureSite.incl n).toFun)) :=
  Pasting.Map.ext fun r => Subtype.ext (congrArg (fun p => Pasting.Map.app p r.val)
    (Ran.res_target (PureSite.incl n) P (Positive.arrow (site n) g)))

end
end WeakUnits.Rezk.Kan.Enriched.Labels
