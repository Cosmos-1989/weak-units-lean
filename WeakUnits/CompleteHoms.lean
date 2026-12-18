module
public import WeakUnits.CompleteSlice
public import WeakUnits.IteratedCompleteness
public import WeakUnits.HomsSegal

@[expose] public section

/-! # Completeness inherited by hom diagrams in every dimension -/
namespace WeakUnits.Theta
open Site

open Pasting (Arrow Simp Map simplex)
variable {C : Cat} {X Y Z T : Pre C} {K L M : Simp} {x y : C.Obj} {n m k : Nat}

namespace Positive
open Strings Collapse.Wreath
variable {D : Cat} {W : Wide C} {V : Wide D} {F : Index V W}

namespace Outer
noncomputable section
open Pasting (KanFibration KanObject TrivialFibration)
open Pasting.Arc (Still Rel atEnd)
open Boundary
variable {X : Pre (wreath C)} {Z : Simp} {A : Boundary (restrict W.step X) Z}

open Pasting.Degeneracy (Full)

theorem Total.inheritAlong {X Y : Pre (theta n)} {R : Simp}
    {B : Boundary (restrict (site n) Y) R}
    (k : Total n Y B) (d : B.Good (Support.thetaSystem n))
    (p : Transform X Y) (w : ∀ x, Full (p.val x) (B.proj x))
    (A : Boundary (restrict (site n) X) Z) : Total n X A := by
  induction n generalizing Z R with
  | zero => trivial
  | succ n ih =>
    exact ⟨Transport.complete (C := theta n) p A d k.first (w _),
      ih k.next d.next (Transport.underMap p) (Transport.full_under p w) A.suspended⟩

namespace Action

theorem full_hom {a b : (ob X).obj 0} (h : (domBase A).app a = (domBase A).app b)
    (x : C.Obj) : Full ((forget a b).val x) (A.suspended.proj x) where
  mono _ _ _ e := Subtype.ext e
  includeFibre u v e :=
    ⟨⟨v,(pair_iff h _).mp (e.trans ((pair_iff h _).mpr u.property))⟩,rfl⟩

theorem hom_complete {T : Pre (theta (n+1))}
    {B : Boundary (restrict (site (n+1)) T) Z}
    (k : Total (n+1) T B) (d : B.Good (Support.thetaSystem (n+1)))
    {a b : (ob T).obj 0} (h : (domBase B).app a = (domBase B).app b) :
    Rezk (n := n) (hom T a b) :=
  k.next.inheritAlong d.next (forget a b) (full_hom h) (closed _ _)

end Action

/-- A complete Segal target in the lifting presentation. -/
structure CompleteSegal (T : Pre (theta n)) : Prop where
  fibrant : SegalFibrant (Support.thetaSystem n) T
  complete : Rezk T

theorem CompleteSegal.hom {T : Pre (theta (n+1))} (k : CompleteSegal T)
    (a b : (ob T).obj 0) : CompleteSegal (n := n) (Action.hom T a b) := by
  have d := good k.fibrant (site (n+1))
  have h : (domBase (closed (site (n+1)) T)).app a =
      (domBase (closed (site (n+1)) T)).app b := rfl
  exact ⟨Action.hom_segal (over_closed k.fibrant.injective _) d h,
    Action.hom_complete k.complete d h⟩
end
end Outer

end Positive
end WeakUnits.Theta
