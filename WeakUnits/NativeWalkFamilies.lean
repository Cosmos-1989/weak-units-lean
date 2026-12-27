module
public import WeakUnits.NativePathComparison
public import WeakUnits.PathRelabelling

@[expose] public section

/-! # Relative comparison for factor-closed families in a free path layer -/

namespace WeakUnits.Cells.Plane.PathCode
open Native Theta Theta.Site Theta.Positive Theta.Positive.PureSite
open Native.FreeSource Native.Diagram Rewriting Rewriting.Incidence
noncomputable section
variable {O : Type} {E : (objects O).Ends → Type}

/-- The preimage of a family containing the one-cell letters contains
all the one-edge walks, with no condition on coincident endpoints. -/
theorem includes_walks {D : Alphabet.Word (one E) → Prop}
    (i : ∀ ⦃x⦄, (letters₁ E).generated x → D x) :
    ∀ ⦃y⦄, Pure.generators (graphOf E) y → Term.inverse (walkIso E).inv D y := by
  intro y h
  obtain ⟨a,rfl⟩ := (Pure.generator_iff _ _).mp h
  apply i
  exact ⟨a,((walkIso E).left _).symm.trans (congrArg (walkIso E).inv.app (generator a))⟩

/-- The degree-one statement on the actual pure nerve of the free layer,
including all presentations of any family closed under proper factors. -/
theorem native_family {Z : Pre (siteCat 1)} (k : SegalFibrant (system 1) Z)
    {D : Alphabet.Word (one E) → Prop} (d : Term.Closed D)
    (i : ∀ ⦃x⦄, (letters₁ E).generated x → D x)
    (e : Fin 2 → (space (Term.sections d) Z).obj 0) :
    PathRestriction.All (select Z ((letters₁ E).family d i).initial) e :=
  (walkIso E).paths_on Z (takes_core E) (Term.takes_inverse (walkIso E) d)
    ((letters₁ E).family d i).initial
    (Pure.family (Term.closed_inverse (walkIso E).inv d) (includes_walks i)).initial e
    (Pure.relative (Term.closed_inverse (walkIso E).inv d) (includes_walks i) k)

end
end WeakUnits.Cells.Plane.PathCode
