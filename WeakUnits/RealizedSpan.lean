module
public import WeakUnits.RealizedMaps

@[expose] public section

/-! # The composition span computes the map between canonical realizations -/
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

theorem canonical (A : Marking (globes n) P) : Realized A (insert A) :=
  ⟨Realization.complete _,Transform.id _,fun _ => ⟨Pasting.identity _,.refl _,.refl _⟩,
   rfl,fun _ h => Realization.unique A (Realization.complete _) h⟩

def RealizesMap (s : Realized A b) (t : Realized D e) (q : Mor P Q) (f : Transform X Y) :=
  Agrees b e q f ∧
  (∀ g : Transform X Y, Agrees b e q g → (X.maps Y).cls g.plain = (X.maps Y).cls f.plain) ∧
  ∃ u : Transform (realize A) (realize D), (insert A).seq (arrow (site n) u) = q.seq (insert D) ∧
    ((realize A).maps Y).cls (u.thenMap t.compare).plain =
      ((realize A).maps Y).cls (s.compare.thenMap f).plain

theorem Agrees.realizes (s : Realized A b) (t : Realized D e) {q : Mor P Q} {f : Transform X Y}
    (h : Agrees b e q f) : RealizesMap s t q f := by
  have r : (A.valid (realize D)).has (q.seq (insert D)).plain := by
    apply valid_reflect t.equiv
    change (A.valid Y).has (q.seq ((insert D).seq (arrow _ t.compare))).plain
    rw [t.square]
    exact h.valid s
  obtain ⟨u,v⟩ := (Realization.adjoints A (Realization.complete _) _).mpr r
  refine ⟨h,fun g l => s.detect t.1 (Eq.trans l (Eq.symm h)),u,v,
    (canonical A).detect t.1 ?_⟩
  change (P.maps _).cls (((insert A).seq (arrow _ u)).seq (arrow _ t.compare)).plain =
    (P.maps _).cls (((insert A).seq (arrow _ s.compare)).seq (arrow _ f)).plain
  rw [v,s.square]
  change (P.maps _).cls (q.seq ((insert D).seq (arrow _ t.compare))).plain = _
  rw [t.square]
  exact Eq.symm h

def BySpan (s : Realized A b) (t : Realized D e) (q : Mor P Q)
    (l : Transform Z X) (r : Transform Z Y) :=
  Pointwise l ∧ ∃ f : Transform X Y, RealizesMap s t q f ∧
    (Z.maps Y).cls (l.thenMap f).plain = (Z.maps Y).cls r.plain

theorem by_span (s : Realized A b) (t : Realized D e) {q : Mor P Q}
    {l : Transform Z X} {r : Transform Z Y} (w : Pointwise l)
    (v : Mor P (restrict (site n) Z)) (a : v.seq (arrow (site n) l) = b)
    (d : v.seq (arrow (site n) r) = q.seq e) : BySpan s t q l r := by
  obtain ⟨f,h⟩ := (w.local Y t.1).onto r.plain
  rw [← Transform.plain_forget f] at h
  refine ⟨w,Transform.forget f,Agrees.realizes s t ?_,h⟩
  unfold Agrees
  rw [← a,← d]
  exact congrArg (pre v Y).components h
end
end Assembly

end Positive
end WeakUnits.Theta
