module
public import WeakUnits.RestrictedFibreSpan

@[expose] public section

/-! # Functoriality and trivial fibrations after arbitrary restriction of presentations -/
namespace WeakUnits.Bar.Diagram.Base
open Ordinary Pasting Fillers
variable {I J L : Category.{0,0}} {Z : Simp} {P : Diagram J}
    (A : Base P Z) (s : P.limit.obj 0) (F : Fun I J)

theorem bridge_id : A.onBridge s (ident J) = identity (A.bridge s) := rfl

theorem obstruction_id : A.onObstruction s (ident J) = identity (A.coneFibre s) := rfl

theorem bridge_comp (G : Fun L I) :
    (A.onBridge s F).thenMap ((A.reindex F).onBridge ((P.restrict F).app s) G) =
      A.onBridge s (seq G F) := rfl

theorem obstruction_comp (G : Fun L I) :
    (A.onObstruction s F).thenMap ((A.reindex F).onObstruction ((P.restrict F).app s) G) =
      A.onObstruction s (seq G F) := rfl

theorem restricted_span (a : ∀ j, Acyclic (P.obj j)) (k : ∀ j, KanFibration (A.proj j)) :
    TrivialFibration ((A.reindex F).toSection ((P.restrict F).app s)) ∧
    TrivialFibration ((A.reindex F).toObstruction ((P.restrict F).app s)) ∧
    ((A.reindex F).toSection ((P.restrict F).app s)).thenMap (A.reindex F).limit.proj =
      ((A.reindex F).toObstruction ((P.restrict F).app s)).thenMap (Fork.last _ _) :=
  ⟨TrivialFibration.seq (forgetPath_trivial _ _ _ (limit_acyclic fun i => a (F.obj i)))
    (A.reindex F).functionPullback.symm.trivial,
    sendPath_trivial _ _ _ ((A.reindex F).readCone_kan fun i => k (F.obj i)),rfl⟩

theorem obstruction_equiv (h : HEquiv (induced F)) (k : KanObject Z) :
    HEquiv (A.onObstruction s F) :=
  toFibre_equiv (constant_square (induced F) (identity Z)) _ k k
    (Functions.object k) (Functions.object k) ⟨identity _,.refl _,.refl _⟩
    (Functions.equiv h Z)

end WeakUnits.Bar.Diagram.Base
