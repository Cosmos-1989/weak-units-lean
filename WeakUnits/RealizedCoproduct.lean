module
public import WeakUnits.RealizedSpan
public import WeakUnits.OccupiedSummands

@[expose] public section

/-! # The canonical sum of the realized inclusions is a pointwise equivalence -/

namespace WeakUnits.Theta.Positive.Assembly
open Site
open Disks (globes)
open Outer (CompleteSegal)
open Realization (Pointwise realize insert send)
noncomputable section
variable {n : Nat} {I J : Type} {P Q : Space (site n)}
  {E F : I → Space (site n)} {D : J → Space (site n)}
  {X Y : Pre (theta n)} {M : Marking (globes n) P}

theorem succeeds.comparison {p : Mor P (restrict (site n) X)} {q : Mor P (restrict (site n) Y)}
    (s : succeeds M p) (t : succeeds M q) (k : CompleteSegal X) (l : CompleteSegal Y)
    {f : Transform X Y} (e : p.seq (arrow (site n) f) = q) : Pointwise f := by
  subst q
  apply Realization.Local.pointwise _ k l
  intro T r
  exact Pasting.HEquiv.cancel_right (s.choose_spec T r) (t.choose_spec T r)

namespace Coproduct
variable (A : ∀ i, Marking (globes n) (E i))

def injection (i : I) : Marking.Hom (A i) (marks A) :=
  ⟨inj E i,fun _ _ h => h⟩

abbrev terms (i : I) := realize (A i)
abbrev joint := fullSum (terms A)

def compare : Transform (joint A) (realize (marks A)) :=
  Sums.casesMap (fun i => send (injection A i))

theorem on_term (i : I) :
    (includeSum (terms A) i).thenMap (compare A) = send (injection A i) := rfl

theorem on_labels :
    (sumMap (fun i => insert (A i))).seq (arrow (site n) (compare A)) = insert (marks A) :=
  Mor.ext fun x m u => congrArg (fun g => ((Mor.val g x).app (m := m) u.2))
    (Realization.natural (injection A u.1))

theorem universal : succeeds (marks A) (sumMap (fun i => insert (A i))) :=
  disjoint A _ fun i => ⟨_,Realization.presents (A i)⟩

theorem complete : CompleteSegal (joint A) :=
  Sums.complete_sum fun i => Realization.complete (A i)

theorem pointwise : Pointwise (compare A) :=
  (universal A).comparison ⟨_,Realization.presents _⟩ (complete A)
    (Realization.complete _) (on_labels A)

end Coproduct

end
end WeakUnits.Theta.Positive.Assembly
