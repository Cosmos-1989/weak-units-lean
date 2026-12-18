module
public import WeakUnits.BinaryPresentation
public import WeakUnits.ClosedComponents

@[expose] public section

/-! # Realized maps on the chosen and canonical models of a positive diagram -/
namespace WeakUnits.Theta
open Site

open Pasting (Arrow Simp Map simplex)
variable {C : Cat} {X Y Z T : Pre C} {K L M : Simp} {x y : C.Obj} {n m k : Nat}

namespace Positive
open Strings Collapse.Wreath
variable {D : Cat} {W : Wide C} {V : Wide D} {F : Index V W}

variable {P Q R G H : Space W}
open Pasting (KanFibration TrivialFibration KanObject HEquiv Homotopic Homotopy)

namespace Assembly
noncomputable section
open Pasting (SimpIso)
open Pasting.Families (pi)
variable {I : Type} {E F : I → Space W} {Y : I → Pre C}
    {B : Collapses C}

open Realization (realize insert Pointwise Local pre)
open Outer (CompleteSegal)
open Disks (globes)
variable {P Q : Space (site n)} {X Y Z : Pre (theta n)}
    {A : Marking (globes n) P} {D : Marking (globes n) Q}
    {b : Mor P (restrict (site n) X)} {e : Mor Q (restrict (site n) Y)}

theorem valid_reflect {f : Transform X Y} (w : Pointwise f)
    (h : (A.valid Y).has (b.seq (arrow (site n) f)).plain) :
    (A.valid X).has b.plain := by
  intro i t k
  exact (Pasting.ComponentsOf.image_iff (f := X.act ((globes n).arrow i))
    (g := Y.act ((globes n).arrow i)) (i := f.val _) (j := f.val _)
    (f.natural _) (w _) (w _) _).mp (h i t k)

theorem Realized.detect (s : Realized A b) (k : CompleteSegal Y) {f g : Transform X Y}
    (h : (P.maps _).cls (b.seq (arrow (site n) f)).plain =
      (P.maps _).cls (b.seq (arrow (site n) g)).plain) :
    (X.maps Y).cls f.plain = (X.maps Y).cls g.plain := by
  obtain ⟨m,u⟩ := (realized_iff _ _ s.1).mp s
  have c : Pasting.ComponentsOf.Closed (A.valid Y) := fun l => A.components l
  exact (u Y k).one (c.one h)

def Realized.compare (s : Realized A b) : Transform (realize A) X := s.2.choose

theorem Realized.equiv (s : Realized A b) : Pointwise s.compare := s.2.choose_spec.1

theorem Realized.square (s : Realized A b) :
    (insert A).seq (arrow (site n) s.compare) = b := s.2.choose_spec.2.1

def Agrees (b : Mor P (restrict (site n) X)) (e : Mor Q (restrict (site n) Y))
    (q : Mor P Q) (f : Transform X Y) :=
  (P.maps _).cls (b.seq (arrow (site n) f)).plain = (P.maps _).cls (q.seq e).plain

theorem Agrees.valid (s : Realized A b) {q : Mor P Q} {f : Transform X Y}
    (h : Agrees b e q f) : (A.valid Y).has (q.seq e).plain := by
  have m := ((realized_iff _ _ s.1).mp s).choose
  refine A.components ?_ (((A.post f).app ⟨b.plain,m⟩).property)
  rw [Simp.quotient_zero,Simp.quotient_zero]
  exact h
end
end Assembly

end Positive
end WeakUnits.Theta
