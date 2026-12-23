module
public import WeakUnits.PureBoundaryProbes
public import WeakUnits.FibreLevels

@[expose] public section

/-! # Invariance of globular truncation under positive restriction and replacement -/
namespace WeakUnits.Theta.Positive
open Site
open Pasting (Arrow Simp Map TrivialFibration KanObject HEquiv)
noncomputable section
variable {C : Cat} {W : Wide C} {n : Nat}

namespace Augmented

namespace Wall
variable {S : Support C} {x y z : C.Obj} {K : SetPre C}

variable {U : Subsite W} (r : Closed S U) (pt : S.globe C.pt) (all : ∀ x, S.globe x → U.mem x)
    (a : Shape U) (b : S.globe a.val) {X : Pre C} {Y : Pre (allowed U)}
open Pasting (simplex SimpIso)

variable (u : Transform (cut U X) Y)

def change : Map (space (S.proper a.val) X) (space (border r a) Y) :=
  ((ordinary pt b X).to.thenMap ((track r pt all u).out (probes pt a.val))).thenMap
    (pure r pt all a b Y).inv

theorem square (t : (X.obj a.val).obj n) :
    (evaluate Y (border r a)).app ((u.val (coord U a)).app t) =
      (change r pt all a b u).app ((evaluate X (S.proper a.val)).app t) := by
  refine ((pure r pt all a b Y).left _).symm.trans (congrArg (pure r pt all a b Y).inv.app ?_)
  apply Mor.ext
  intro g m s
  let f := project r pt all a g s.1.property.1
  exact (congrArg ((Y.obj (coord U (atShape pt all g))).act s.2)
    (u.natural f t).symm).trans ((u.val (coord U (atShape pt all g))).natural s.2 _).symm

theorem equiv (h : InjectiveFibrant X) (k : InjectiveFibrant Y)
    (e : ∀ t, HEquiv (u.val (coord U t))) : HEquiv (change r pt all a b u) :=
  ((HEquiv.of_iso (ordinary pt b X)).comp
    (Mor.out_equiv (a := track r pt all u) (fun _ => e _) (outer_fibrant pt h)
      (inner_fibrant r pt all k) _)).comp (HEquiv.of_iso (pure r pt all a b Y).symm)

open Outer.UnitPaths.Globe (boundaries)

include pt all b in
theorem transfer (h : InjectiveFibrant X) (k : InjectiveFibrant Y)
    (e : ∀ t, HEquiv (u.val (coord U t))) (d : boundaries n S X a.val) :
    boundaries n (system r) Y (coord U a) :=
  Pasting.Fillers.Level.transfer (f := u.val (coord U a)) (g := change r pt all a b u)
    (square r pt all a b u) (evaluate_fib h _) (evaluate_fib k _)
    (space_kan h _) (space_kan k _) (e a) (equiv r pt all a b u h k e) d

end Wall


end Augmented
end
end WeakUnits.Theta.Positive
