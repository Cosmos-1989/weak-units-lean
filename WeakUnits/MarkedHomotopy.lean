module
public import WeakUnits.CoveredMarking
public import WeakUnits.LocalTests

@[expose] public section

/-! # Comparison tests are constant on components of the labelling space -/
namespace WeakUnits.Theta
open Site

open Pasting (Arrow Simp Map simplex)
variable {C : Cat} {X Y Z T : Pre C} {K L M : Simp} {x y : C.Obj} {n m k : Nat}

namespace Positive
open Strings Collapse.Wreath
variable {D : Cat} {W : Wide C} {V : Wide D} {F : Index V W}

variable {P Q R G H : Space W}
open Pasting (KanFibration TrivialFibration KanObject HEquiv Homotopic Homotopy)

namespace Mor
open Pasting.Cylinder (const)

def preSlide (u : (P.maps Q).obj 1) (s : (Q.maps R).obj n) (t : Arrow n 1) :
    (P.maps R).obj n where
  val x := ⟨fun w => (s.val x).app ((u.val x).app (w.1,w.2.comp t),w.2),by
    intro k m v w
    exact (congrArg (fun z => (s.val x).app (m := k) (z,v.comp w.2))
      ((u.val x).natural v (w.1,w.2.comp t))).trans
        ((s.val x).natural v ((u.val x).app (w.1,w.2.comp t),w.2))⟩
  natural a h w :=
    (congrArg (fun z => (s.val _).app (z,w.2)) (u.natural a h (w.1,w.2.comp t))).trans
      (s.natural a h ((u.val _).app (w.1,w.2.comp t),w.2))

def preSlideHom (u : (P.maps Q).obj 1) (R : Space W) :
    Homotopy ((forget ((P.maps Q).act (const 0 0) u)).into R)
      ((forget ((P.maps Q).act (const 1 0) u)).into R) :=
  ⟨fun s t => preSlide u s t,fun _ _ _ => rfl,fun _ => rfl,fun _ => rfl⟩

theorem into_path {a b : Mor P Q} (h : (P.maps Q).cls a.plain = (P.maps Q).cls b.plain)
    (R : Space W) : Homotopic (a.into R) (b.into R) := by
  have aux {s t : (P.maps Q).obj 0} (d : Components.Path (P.maps Q).edges s t) :
      Homotopic ((forget s).into R) ((forget t).into R) := by
    induction d with
    | step e =>
      obtain ⟨u,rfl,rfl⟩ := e
      exact .step (preSlideHom u R)
    | rev _ ih => exact .symm ih
    | concat _ _ h k => exact .trans h k
  exact aux (Quotient.exact h)

end Mor

open Outer (CompleteSegal)
open Disks (globes)
namespace Realization
variable {X T : Pre (theta n)} {P Q : Space (site n)}
    {A : Marking (globes n) P} {B : Marking (globes n) Q}
    {p q : Mor P (restrict (site n) X)} {h : (A.valid X).has p.plain}
    {g : (A.valid X).has q.plain}

theorem test_path (e : (P.maps _).cls p.plain = (P.maps _).cls q.plain) (T : Pre (theta n)) :
    Homotopic (test A p h T) (test A q g T) := by
  have u := (Mor.into_path e (restrict (site n) T)).pre (restriction (site n) X T)
  have d := Pasting.ComponentsOf.homotopic (S := Pasting.full (X.maps T)) (T := A.valid T)
    u (fun r => A.components r) (fun _ => valid _ _ h _) (fun _ => valid _ _ g _)
  let a : Map (X.maps T) (Pasting.full (X.maps T)).toSimp :=
    ⟨fun x => ⟨x,trivial⟩, fun _ _ => rfl⟩
  exact d.pre a

theorem presents_path (e : (P.maps _).cls p.plain = (P.maps _).cls q.plain) :
    Presents A p h ↔ Presents A q g :=
  ⟨fun r _ k => HEquiv.transport (test_path e _) (r _ k),
   fun r _ k => HEquiv.transport (test_path e.symm _) (r _ k)⟩

end Realization

end Positive
end WeakUnits.Theta
