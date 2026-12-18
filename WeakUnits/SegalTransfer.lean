module
public import WeakUnits.AssembleCores
public import WeakUnits.FixedNatural

@[expose] public section

/-! # An injective replacement of a relative Segal family is a Segal diagram -/
namespace WeakUnits.Theta
open Site

open Pasting (Arrow Simp Map simplex)
variable {C : Cat} {X Y Z T : Pre C} {K L M : Simp} {x y : C.Obj} {n m k : Nat}

namespace Positive
open Strings Collapse.Wreath
variable {D : Cat} {W : Wide C} {V : Wide D} {F : Index V W}

namespace Boundary
noncomputable section
open Pasting (PartialMap)
variable {Z : Simp}

open Pasting (StringDiagram SimpIso KanFibration KanObject TrivialFibration HEquiv Sub)
open Pasting.Over.Fields (Record)
variable {X Y : Pre (wreath C)} {R : Shape C} {U V₁ : Sub K} {i : Pasting.Below U V₁}
    {A : Boundary (restrict W.step X) Z} {S : Support C} {J : Columns R}

namespace Core
variable {L : Simp} {X Y : Pre (theta n)} {A : Boundary (restrict (site n) X) Z}
    {B : Boundary (restrict (site n) Y) L}

theorem full_lift {X : Pre C} {A : Boundary (restrict W X) Z} (x : C.Obj) :
    Fills A (full (yo x)) i := by
  intro a p b _ g d
  refine ⟨p.point,(congrArg Label.point d).trans ((power X U).ident a),g _ trivial,?_⟩
  exact p.full_label

theorem transfer (g : Good A (Support.thetaSystem n)) (a : KanObject Z)
    (d : Tests B (Support.thetaSystem n) False) (b : KanObject L)
    (f : Transform X Y) (w : ∀ x, HEquiv (f.val x)) (x : (theta n).Obj) :
    Fills B ((Support.thetaSystem n).core x) i := by
  induction n generalizing Z L with
  | zero =>
    have e : (Support.thetaSystem 0).core x = full _ := Part.ext fun _ => iff_of_true trivial trivial
    rw [e]
    exact full_lift _
  | succ n ih =>
    change Fills B ((Support.thetaSystem n).wreathSystem.core x) i
    erw [← cover_core (Support.thetaSystem n) x]
    exact covered (spinal_transfer (S := Support.thetaSystem n) (W := site n) f g d a b w x)
      (fun j => ih (X := under X) (Y := under Y) (A := suspended A) (B := suspended B)
        g.next (g.tests.ends_kan a) d.next (d.ends_kan b) (f.pull (suspension (theta n)))
        (fun _ => w _) (Shape.slot x j))

theorem segal (g : Good A (Support.thetaSystem n)) (a : KanObject Z)
    (d : InjectiveFibrant Y) (f : Transform X Y) (w : ∀ x, HEquiv (f.val x)) :
    SegalFibrant (Support.thetaSystem n) Y := by
  refine ⟨d,fun x => (exact_mapping _).mp ⟨top _,?_⟩⟩
  intro K U V i p q e
  let b : PartialMap V (Pasting.discrete Unit) := ⟨fun _ _ => (),fun _ _ _ => rfl⟩
  have u := transfer (i := i) g a (tests d _ _) (Pasting.discrete_kan _) f w x
  have l : p.post (Site.test Y i) = sections (power Y U) ((Support.thetaSystem n).core x) q.point :=
    e.trans (congrArg (fun y => Label.restr y (top _)) q.full_label.symm)
  obtain ⟨t,r,_,s⟩ := u q.point p b (PartialMap.ext fun _ _ => rfl)
    (fun _ _ => PartialMap.ext fun _ _ => rfl) l
  exact ⟨(yoneda (power Y V) t).label,s,Label.ext fun h _ =>
    (congrArg ((power Y U).res h) r).trans (q.repr h)⟩

end Core
end
end Boundary
end Positive
end WeakUnits.Theta
