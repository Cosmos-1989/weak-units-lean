module
public import WeakUnits.RowEvaluation

@[expose] public section

/-! # Detecting the essential image of restriction one row at a time -/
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

open Pasting.Degeneracy (inject)
variable (F : Index V W) (f : Mor Y (A.pull (expand F))) (B : Space (inj W))

abbrev tested : Pasting.Sub (iter Y (B.pull (expand F))).hoend :=
  (comparison F f B).image.test

def allowed : Pasting.Sub (Ran.derived Y (B.pull (expand F))) where
  has r := (tested F f B).has ((fubini _ _).to.app r)
  stable u r h := by
    rw [(fubini _ _).to.natural]
    exact (tested F f B).stable u h

theorem closed : Pasting.ComponentsOf.Closed (allowed F f B) := by
  intro n m r s e h
  let z := (fubini Y (B.pull (expand F))).to
  exact (comparison F f B).image.components ((z.quotient_natural r).trans
    ((congrArg z.components e).trans (z.quotient_natural _).symm)) h

theorem criterion (r : (Ran.derived Y (B.pull (expand F))).obj n) :
    (allowed F f B).has r ↔ ∀ i : Nat, (piece F f B i i).saturation.has
      ((Ran.res (row V i) _ _).app r) :=
  forall_congr' fun i => iff_of_eq (congrArg (piece F f B i i).saturation.has (diagonal _ r i))

def filtered : SimpIso (tested F f B).toSimp (allowed F f B).toSimp where
  to :=
    { app := fun r => ⟨(fubini _ _).inv.app r.val,(congrArg (tested F f B).has
        ((fubini _ _).right r.val)).mpr r.property⟩
      natural := fun u r => Subtype.ext ((fubini _ _).inv.natural u r.val) }
  inv :=
    { app := fun r => ⟨(fubini _ _).to.app r.val,r.property⟩
      natural := fun u r => Subtype.ext ((fubini _ _).to.natural u r.val) }
  left r := Subtype.ext ((fubini _ _).right r.val)
  right r := Subtype.ext ((fubini _ _).left r.val)

def restrictRows : Map (Ran.derived A B) (allowed F f B).toSimp where
  app r := ⟨(change F f B).app r,(congrArg (tested F f B).has (commutes F f B r)).mp
    ((comparison F f B).restricted.app ((fubini _ _).to.app r)).property⟩
  natural u r := Subtype.ext ((change F f B).natural u r)

theorem equivalence (k : ∀ s, KanObject (B.obj s))
    (e : ∀ i j : Nat, HEquiv (inject (piece F f B i j))) :
    HEquiv (restrictRows F f B) := by
  have a := (comparison F f B).equivalence (kan B A k) (kan _ _ (fun _ => k _)) e
  have b : ((fubini A B).to.thenMap (comparison F f B).restricted).thenMap (filtered F f B).to =
      restrictRows F f B := Pasting.Map.ext fun r => Subtype.ext
    ((congrArg (fubini _ _).inv.app (commutes F f B r)).trans ((fubini _ _).left _))
  rw [← b]
  exact ((HEquiv.of_iso (fubini _ _)).comp a).comp (.of_iso _)

end Row
end Positive
end WeakUnits.Theta
