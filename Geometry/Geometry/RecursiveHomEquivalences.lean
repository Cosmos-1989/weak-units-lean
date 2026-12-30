module
public import Geometry.RecursiveHomFunctors

@[expose] public section

/-! # The source weak equivalences computed recursively inside the lower source category -/
namespace WeakUnits.Geometry.GlobularHoms
open CategoryTheory StrictProducts Cells.Native
open Cells.Native.Globular (Model Arrow)
open Cells.Native.Shift.Homs
noncomputable section
variable {n : ℕ}
def Local {X Y : Nonunital n} (u : Hom X Y) :=
  ∀ x y, Categories.weak (Globular.source n) (u.maps x y)

open Tower (Strict)
open Tower.Coord (head equivalent)

theorem induced_iff {X Y : Globular (n+1)} (r : X.Recursive) (s : Y.Recursive)
    (t : Union.Raw.Map X Y) (m : t.Marked) :
    t.DK ↔ ((head t).OntoMod (equivalent Y)) ∧ Local (induced r s t m) := by
  cases t with
  | @step _ _ _ _ _ _ _ j L K V W p q =>
    have b : 0+1+n ≤ n+1 := by omega
    have z := Tower.Strict.inner m
    refine (criterion r b s (p := p) (q := q)).trans (and_congr Iff.rfl ?_)
    constructor
    · rintro ⟨_,k⟩ x y
      exact k PUnit.unit x y
    · intro k
      refine ⟨z,?_⟩
      rintro ⟨⟩ x y
      exact k x y

def essential {X Y : Source (n+1)} (t : X ⟶ Y) :=
  (head (show Arrow X.val Y.val from t).read).OntoMod (equivalent Y.val.val)

theorem recursive_criterion {X Y : Source (n+1)} (t : X ⟶ Y) :
    Categories.weak (Globular.source (n+1)) t ↔ essential t ∧ Local (recursiveMap t) :=
  induced_iff X.val.property Y.val.property (show Arrow X.val Y.val from t).read
    (show Arrow X.val Y.val from t).marked

end
end WeakUnits.Geometry.GlobularHoms
