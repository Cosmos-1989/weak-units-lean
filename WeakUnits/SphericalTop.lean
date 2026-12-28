module
public import WeakUnits.SphericalTruncation
public import WeakUnits.FoldedTruncation

@[expose] public section

/-! # Testing the top hom spaces on theta shapes and on products of simplices -/

namespace WeakUnits.Theta
open Site Positive Positive.Rect Positive.Rect.Multi
open Pasting (SphericalZero KanObject truncated_iff_spheres)
noncomputable section
variable {C : Cat} {S : Support C} {d : Height S} {z w : C.Obj} {n : Nat}

theorem Rim.fibre_kan {X : Pre C} (r : Rim d z w) (h : InjectiveFibrant X)
    (p : ParallelPair S z (X.level 0)) : KanObject (r.fibre X p) :=
  Pasting.KanFibration.domain (Pasting.TrivialFibration.kan (r.iso p).trivial)
    (Pasting.Over.kan _ (d.unit_fibration h w) _)

def SphereTop : ∀ {n}, Pre (theta n) → Prop
  | 0, X => SphericalZero (X.obj ())
  | n+1, X => ∀ p, SphericalZero ((topRim n).fibre X p)

def SphereHoms : ∀ {n}, Pre (product n) → Prop
  | 0, U => SphericalZero (U.obj ())
  | n+1, U => ∀ z : Tuple.Points (C := product n) U 1, SphereHoms (n := n) (Tuple.fibre U z)

theorem top_spheres {X : Pre (theta n)} (h : InjectiveFibrant X) :
    Top X ↔ SphereTop X := by
  cases n with
  | zero => exact truncated_iff_spheres (object_kan h ())
  | succ n => exact forall_congr' fun p => truncated_iff_spheres ((topRim n).fibre_kan h p)

theorem hom_spheres {U : Pre (product n)} (h : InjectiveFibrant U) :
    TopHoms U ↔ SphereHoms U := by
  induction n with
  | zero => exact truncated_iff_spheres (object_kan h ())
  | succ n ih => exact forall_congr' fun z => ih (Tuple.injective h z)

theorem compare_spheres {X : Pre (theta n)} {U : Pre (product n)}
    (k : Outer.CompleteSegal X) (l : InjectiveFibrant U)
    (f : Transform (multi X) U) (e : ∀ t, Pasting.HEquiv (f.val t)) :
    SphereTop X ↔ SphereHoms U :=
  (top_spheres k.fibrant.injective).symm.trans
    ((top_comparison k l f e).trans (hom_spheres l))

end
end WeakUnits.Theta
