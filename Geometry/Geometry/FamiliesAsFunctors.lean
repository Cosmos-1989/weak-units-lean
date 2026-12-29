module
public import Geometry.FunctorialSystemUnits
public import WeakUnits.DiagramLocalizations

@[expose] public section

/-! # The slice over S and functors on its category of elements at the level of localizations -/
namespace WeakUnits.Geometry.KanQuillen
open CategoryTheory Limits Opposite HomotopicalAlgebra
open scoped Simplicial
noncomputable section
namespace Sections.Elements
open Theta.Bisimplex.Total.SimplexIndex
open Ordinary (RelFun Relative LocalizedInverses DiagramInverses Zigzag)
variable {S : Pasting.Simp}

open Ordinary.Diagrams (post)

def toFunctors (S : Pasting.Simp) :=
  ((liftSections S).follow (read S)).follow (display S)
def fromFunctors (S : Pasting.Simp) :=
  (replaceValues S).follow ((write S).follow (takeDiagonal S))

theorem comparison (S : Pasting.Simp) : DiagramInverses (toFunctors S) (fromFunctors S) :=
  ((slice_diagrams S).comp (local_diagrams S)).comp (functor_diagrams S)

theorem localizations (S : Pasting.Simp) : LocalizedInverses (toFunctors S) (fromFunctors S) :=
  (comparison S).localize_both (slice_laws S) (functor_laws S) (slice_ids S) (functor_ids S)

theorem equivalence (S : Pasting.Simp) : Rezk.Kan.MG.Equivalence (toFunctors S) :=
  (localizations S).infinity

theorem parametrized (S : Pasting.Simp) (I : Relative.{0,0}) :
    LocalizedInverses (post I (toFunctors S)) (post I (fromFunctors S)) :=
  Ordinary.Diagrams.localized I (comparison S) (slice_laws S) (functor_laws S)
    (slice_ids S) (functor_ids S)

theorem restriction {I J : Relative.{0,0}} (S : Pasting.Simp) (u : RelFun J I) :
    (Ordinary.Diagrams.pre (slice S) u).follow (post J (toFunctors S)) =
      (post I (toFunctors S)).follow (Ordinary.Diagrams.pre (localFunctors S) u) :=
  Ordinary.Diagrams.restriction u _

end Sections.Elements
end
end WeakUnits.Geometry.KanQuillen
