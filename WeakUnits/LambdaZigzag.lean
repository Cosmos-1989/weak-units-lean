module
public import WeakUnits.LambdaCompletion

@[expose] public section

/-! # Strictly commuting comparison through the marked left Kan adjoint -/
namespace WeakUnits.Theta
open Site

open Pasting (Arrow Simp Map simplex)
variable {C : Cat} {X Y Z T : Pre C} {K L M : Simp} {x y : C.Obj} {n m k : Nat}

namespace Positive
open Strings Collapse.Wreath
variable {D : Cat} {W : Wide C} {V : Wide D} {F : Index V W}

variable {P Q R G H : Space W}
open Pasting (KanFibration TrivialFibration KanObject HEquiv Homotopic Homotopy)

open Outer (CompleteSegal)
open Disks (globes)
namespace Realization
noncomputable section
variable {X Y T : Pre (theta n)} {P Q : Space (site n)}
    {A : Marking (globes n) P} {B : Marking (globes n) Q}

namespace Lambda
open Outer.GlobeInverse renaming lift → forceMap
open Outer.GlobeInverse (marks exact_marks local_inclusion)

local notation "Φ" => Forms.thetaForms n
variable (A) (k : CompleteSegal X) (p : Mor P (restrict (site n) X))
    (h : (A.valid X).has p.plain)

def flat (k : CompleteSegal X) (p : Mor P (restrict (site n) X))
    (h : (A.valid X).has p.plain) : Marks.Hom (A.image Φ) (marks X) where
  map := (Φ).extend p
  keep := by
    rintro i _ ⟨v,g,rfl⟩
    apply (exact_marks k i _).mpr
    have e := congrArg (fun f => (Mor.val f ((globes n).upper i)).app v) ((Φ).back_extend p)
    exact (congrArg (X.act ((globes n).arrow i)).saturation.has e).mpr ((A.on_vertices _).mp h i v g)

def link (k : CompleteSegal X) (p : Mor P (restrict (site n) X))
    (h : (A.valid X).has p.plain) : Transform (realize A) (obj X) :=
  Completion.map (flat A k p h).push

theorem square : (insert A).seq (arrow (site n) (link A k p h)) =
    p.seq (arrow (site n) (unit X)) := by
  have e := congrArg (fun f => (label A).seq (arrow (site n) f))
    (Completion.natural (flat A k p h).push)
  exact e.trans (congrArg (fun f => f.seq (arrow (site n) (unit X))) ((Φ).back_extend p))

theorem push_test : Pointwise (link A k p h) ↔ Presents A p h := by
  have z : (label A).seq (arrow (site n) (flat A k p h).push) =
      p.seq (arrow (site n) (marks X).inclusion) :=
    congrArg (fun f => f.seq (arrow (site n) (marks X).inclusion)) ((Φ).back_extend p)
  let w := ((A.post (marks X).inclusion).app ⟨_,h⟩).property
  refine (Completion.detects _).symm.trans ((adjoint_iff _ _ w z).trans ?_)
  apply forall_congr'
  intro T
  apply forall_congr'
  intro l
  have e := local_inclusion X _ l
  change HEquiv (((marks X).inclusion.into T).thenMap (test A p h T)) ↔ _
  exact ⟨HEquiv.cancel_left e,fun s => e.comp s⟩

theorem zigzag (r : Presents A p h) : Pointwise (unit X) ∧
    Pointwise (link A k p h) ∧
    (insert A).seq (arrow (site n) (link A k p h)) = p.seq (arrow (site n) (unit X)) :=
  ⟨pointwise k,(push_test A k p h).mpr r,square A k p h⟩

end Lambda
end
end Realization
end Positive
end WeakUnits.Theta
