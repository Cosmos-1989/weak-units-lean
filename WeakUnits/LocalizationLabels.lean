module
public import WeakUnits.FiniteMapping
public import WeakUnits.SmallVerticalEquivalence

@[expose] public section

/-! # Mapping spaces on the positive, pure and rectangular sites -/

namespace WeakUnits.Rezk.Kan.Enriched.Labels
open Theta Theta.Site Theta.Positive Theta.Strings Theta.Collapse.Wreath
open Tamsamani (Hom)
open Basis (asHom hom_equiv)
noncomputable section
universe u
variable {n : Nat} {P : Positive.Space (site n)}
    (A : Marking (Disks.globes n) P) (T : Pre (theta n)) {S : Tamsamani.Space.{u} 0}
    (f : Hom S (asSpace ((Realization.realize A).maps T)))

def valid : Hom S (asSpace (A.valid T).toSimp) :=
  f.comp (asHom (Realization.project A T))

def positive : Hom S (asSpace (A.coherent T).toSimp) :=
  (valid A T f).comp (asHom (PureSite.includeStrict A T))

def pureSite : Hom S (asSpace (PureSite.marked A T).toSimp) :=
  (positive A T f).comp (asHom (PureSite.down A T))

def rectangles : Hom S (asSpace (Disks.rectDerived A T).toSimp) :=
  (valid A T f).comp (asHom (Disks.comparison A T))

theorem through_pure :
    (pureSite A T f).comp (asHom (PureSite.markedRows A T)) = rectangles A T f := by
  exact congrArg (fun d => (valid A T f).comp (asHom d)) (PureSite.factor A T)

theorem comparison (k : Outer.CompleteSegal T) (e : Invertible f) :
    Invertible (valid A T f) ∧ Invertible (positive A T f) ∧
    Invertible (pureSite A T f) ∧ Invertible (rectangles A T f) := by
  have a : Invertible (valid A T f) :=
    e.comp (hom_equiv (.of_trivial (Realization.lifting A k)))
  have b := a.comp (hom_equiv (PureSite.include_equiv A k.fibrant))
  have c := b.comp (hom_equiv (PureSite.down_equiv A k.fibrant))
  exact ⟨a,b,c,through_pure A T f ▸
    c.comp (hom_equiv (PureSite.markedRows_equiv A T k.fibrant))⟩

end
end WeakUnits.Rezk.Kan.Enriched.Labels
