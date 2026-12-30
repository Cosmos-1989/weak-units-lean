module
public import WeakUnits.ActualPositiveMaps
public import WeakUnits.EnrichedFibrancy

@[expose] public section

/-! # Reading non-augmented mapping simplices as full charts -/
namespace WeakUnits.Theta.Positive.Concrete
open Site
open Pasting (Arrow Map)
noncomputable section
variable {C : Cat} {W : Wide C} {X : SetPre (Augmented.cat W)}
/-- Evaluate an enriched map out of a discrete presheaf on the
identity simplex. There is no new value at the adjoined object. -/
def charts (r : X.obj none → False) (R : Pre (Augmented.cat W)) :
    Map ((Augmented.forget X.const).maps (Augmented.forget R)) (Indexed.labels X R) where
  app {n} p := {
    app := fun {x} => match x with
      | none => fun t => (r t).elim
      | some x => fun t => (p.val x).app (t, Arrow.ident n)
    natural := by
      rintro (_|x) (_|y) f t
      · exact (r t).elim
      · cases f
      · exact (r t).elim
      exact p.natural f.val f.property (t, Arrow.ident n) }
  natural := by
    intro m n a p
    apply NatMap.ext
    rintro (_|x) t
    · exact (r t).elim
    exact (p.val x).natural a (t, Arrow.ident n)

end
end WeakUnits.Theta.Positive.Concrete
