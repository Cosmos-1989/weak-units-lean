module
public import WeakUnits.RowSpines

@[expose] public section

/-! # Every row of a complete theta space admits a pointwise complete Segal replacement -/
namespace WeakUnits.Theta
open Site

open Pasting (Arrow Simp Map simplex)
variable {C : Cat} {X Y Z T : Pre C} {K L M : Simp} {x y : C.Obj} {n m k : Nat}

namespace Positive
open Strings Collapse.Wreath
variable {D : Cat} {W : Wide C} {V : Wide D} {F : Index V W}

variable {P Q R G H : Space W}
open Pasting (KanFibration TrivialFibration KanObject HEquiv Homotopic Homotopy)

namespace Row
open Rect
open Bar (Bifunctor)
open Pasting (SimpIso)
variable {A B G H : Space (inj W)} {Y T : Space (inj V)}

noncomputable section
open Boundary (Good under closed)
open Outer (Total CompleteSegal)
open Pasting.Over.Fields (Record)
variable {X T : Pre (wreath C)} {S : Support C} {Z : Simp}
    {A : Boundary (restrict W.step T) Z}

abbrev fibrantModel (X : Pre C) := Entire.diagram (Ran.replace (Entire.whole X))

def replace (X : Pre C) : Transform X (fibrantModel X) :=
  Entire.transform (Ran.eta (Entire.whole X))

theorem replace_equiv (X : Pre C) (x : C.Obj) : HEquiv ((replace X).val x) :=
  Ran.unit_id (Entire.whole X) x

theorem replace_complete {T : Pre (theta n)} {A : Boundary (restrict (site n) T) Z}
    (g : Good A (Support.thetaSystem n)) (k : KanObject Z) (c : Total n T A) :
    CompleteSegal (fibrantModel T) :=
  c.replace g k (Entire.to_full (Ran.replaced (P := Entire.whole T)
    (fun x => KanFibration.domain (g.kan x) k))) (replace T) (replace_equiv T)

variable {T : Pre (theta (n+1))} (k : CompleteSegal T) (i : Nat)

abbrev family (k : CompleteSegal T) (i : Nat) :=
  targetFamily (W := site n) (S := Support.thetaSystem n)
    (Boundary.good k.fibrant _) i

abbrev model (k : CompleteSegal T) (i : Nat) := fibrantModel (family k i)

def toModel (k : CompleteSegal T) (i : Nat) : Transform (slice T i) (model k i) :=
  (project (W := site n) (S := Support.thetaSystem n) (Boundary.good k.fibrant _) i).thenMap
    (replace (family k i))

theorem equivalent (x : (theta n).Obj) : HEquiv ((toModel k i).val x) :=
  (HEquiv.of_trivial (project_trivial (W := site n) (S := Support.thetaSystem n) (Boundary.good k.fibrant _) i x)).comp (replace_equiv _ x)

theorem complete : CompleteSegal (model k i) := by
  let A := Boundary.closed (site (n+1)) T
  have g : Good A (Support.thetaSystem n).wreathSystem := Boundary.good k.fibrant _
  have t : Total (n+1) T A := k.complete
  let p := Boundary.Bundle.pack (T := fun _ => under T) (A.adjacent i) (fun _ => g.next)
  exact replace_complete (p.good (fun _ => g.next)) (key_kan g i (Pasting.discrete_kan _))
    (p.total (fun _ => g.next) (fun _ => t.next))
end

end Row
end Positive
end WeakUnits.Theta
