module
public import Geometry.DirectJoinFunctor

@[expose] public section

/-! # A strict identification of the join map on every universal tower -/
namespace WeakUnits.Geometry.Subdivision
open CategoryTheory Opposite
open scoped Simplicial
open WeakUnits.CutMaps (Thin)
noncomputable section
variable {I J L : Thin} {T : Type} [SmallCategory T]

open Rewriting Labelled
namespace Universal
variable (X : FreeTower)

theorem Planes.join_form (x : X.Arrow₂) (h : X.genuine₂ x) :
    JoinForm (Planes.comparison X x h) :=
  Subdivision.join_form (puncturedIso (X.rigid₂ x)) (X.collapse₂ x h)
    (direct_change (Theta.Fibre.exchangeProper X.present₂.iso rfl) _
      (Computad.direct₂ (X.read₂ x) (X.count₂ x h)))

theorem Volumes.join_form (x : X.Arrow₃) (h : X.genuine₃ x) :
    JoinForm (Volumes.comparison X x h) :=
  Subdivision.join_form (puncturedIso (X.rigid₃ x)) (X.collapse₃ x h)
    (direct_change (Theta.Fibre.exchangeProper X.present₃.iso rfl) _
      (Computad.direct₃ (X.read₃ x) (X.count₃ x h)))

end Universal

end
end WeakUnits.Geometry.Subdivision
