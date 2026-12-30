module
public import WeakUnits.ConeFunctionPullback

@[expose] public section

/-! # A coherent solution space is the homotopy fibre of the inclusion of constants -/
namespace WeakUnits.Bar.Diagram.Base
open Ordinary Pasting Fillers
variable {J : Category.{0,0}} {Z : Simp} {P : Diagram J} (A : Base P Z)
variable (s : P.limit.obj 0)

abbrev coneFibre := obstruction (constants J Z) (A.readCone.app s)

/-- The chosen cone is the basepoint. The two trivial fibrations
are over the common value in the target. -/
theorem cone_span (d : ∀ j, Acyclic (P.obj j)) (f : ∀ j, KanFibration (A.proj j)) :
    ∃ (R : Simp) (l : Map R A.limit.space) (r : Map R (A.coneFibre s)),
      TrivialFibration l ∧ TrivialFibration r ∧
      l.thenMap A.limit.proj = r.thenMap (Fork.last _ _) :=
  ⟨commonFibre s A.readCone (constants J Z),
    (forgetPath s _ _).thenMap A.functionPullback.inv,sendPath s _ _,
    TrivialFibration.seq (forgetPath_trivial s _ _ (limit_acyclic d))
      A.functionPullback.symm.trivial,
    sendPath_trivial s _ _ (A.readCone_kan f),rfl⟩

theorem cone_equivalence (d : ∀ j, Acyclic (P.obj j)) (f : ∀ j, KanFibration (A.proj j)) :
    ∃ e : Map A.limit.space (A.coneFibre s), HEquiv e ∧
      e.thenMap (Fork.last _ _) = A.limit.proj := by
  obtain ⟨R,l,r,a,b,c⟩ := A.cone_span s d f
  obtain ⟨q,h⟩ := a.lift_map (identity _)
  have k : HEquiv q := HEquiv.cancel_right (.of_trivial a)
    (h.symm ▸ (show HEquiv (identity A.limit.space) from
      ⟨identity _,.refl _,.refl _⟩))
  exact ⟨q.thenMap r,k.comp (.of_trivial b),Map.ext fun t =>
    (congrArg (fun g => Map.app g (q.app t)) c.symm).trans
      (congrArg A.limit.proj.app (congrArg (fun g => Map.app g t) h))⟩

end WeakUnits.Bar.Diagram.Base
