module
public import WeakUnits.TransferPositive

@[expose] public section

/-! # Segal fibrancy and inner completeness after adjoining outer units -/
namespace WeakUnits.Theta
open Site

open Pasting (Arrow Simp Map simplex)
variable {C : Cat} {K L M : Simp} {x y : C.Obj} {n m k : Nat}

namespace Positive
open Strings Collapse.Wreath
variable {D : Cat} {W : Wide C} {V : Wide D} {F : Index V W}

open Pasting (KanFibration TrivialFibration KanObject HEquiv Homotopic Homotopy)

namespace Unital
noncomputable section
open Repetition (disk)
namespace Extension
namespace Pin
open Pasting (PartialMap Sub SimpIso)
open Boundary (Fills under Tests Good)
open Outer (Total CompleteSegal)
variable {P : Space (outer (theta n))} {A : Marks (disk (theta n)) P} {X : Pre (theta (n+1))}

structure Inner (P : Space (outer (theta n))) : Prop where
  regular : Good (family P (site n)) (Support.thetaSystem n)
  complete : Total n (inner P) (family P (site n))

variable (fib : Fibrant P) (f : Mor P (restrict (outer (theta n)) X)) (wk : f.Weak)
    (l : InjectiveFibrant X) (s : ∀ S, (Ran.ground P).Spinal S)
    (g : Inner P)
include fib f wk l s g
theorem unital_core (R : Shape (theta n)) {U V : Sub K} (i : Pasting.Below U V) :
    Fills (Boundary.closed (site (n+1)) X) ((Support.thetaSystem (n+1)).core R) i := by
  let L := Support.thetaSystem n
  have d := Boundary.tests l L.wreathSystem (site n).step
  change Fills _ (L.wreathSystem.core R) i
  erw [← cover_core L R]
  exact Boundary.Core.covered (unital_spine (C := theta n) (P := P) fib f L (site n) l wk s R)
    (fun j => Boundary.Core.transfer (n := n) (X := inner P) (Y := under X)
      g.regular (ends_kan (C := theta n) (P := P) fib) d.next (d.ends_kan (Pasting.discrete_kan _)) (change f)
      (fun _ => wk _) (R.slot j))

theorem segal_fibrant : SegalFibrant (Support.thetaSystem (n+1)) X := by
  refine ⟨l,fun x => (exact_mapping _).mp ⟨top _,?_⟩⟩
  intro K U V i p q e
  let b : PartialMap V (Pasting.discrete Unit) := ⟨fun _ _ => (),fun _ _ _ => rfl⟩
  have r : p.post (Site.test X i) = sections (power X U) ((Support.thetaSystem (n+1)).core x) q.point :=
    e.trans (congrArg (fun y => Label.restr y (top _)) q.full_label.symm)
  obtain ⟨t,u,_,v⟩ := unital_core fib f wk l s g x i q.point p b (PartialMap.ext fun _ _ => rfl)
    (fun _ _ => PartialMap.ext fun _ _ => rfl) r
  exact ⟨(yoneda (power X V) t).label,v,Label.ext fun h _ =>
    (congrArg ((power X U).res h) u).trans (q.repr h)⟩

theorem inner_complete : Change.InnerComplete X :=
  g.complete.transfer g.regular (Boundary.good (segal_fibrant fib f wk l s g) (site (n+1))).next
    (change f) (fun _ => wk _)

end Pin

end Extension

end
end Unital

end Positive
end WeakUnits.Theta
