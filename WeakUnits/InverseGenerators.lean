module
public import WeakUnits.GlobeInverse
public import WeakUnits.MarkedVertices

@[expose] public section

/-! # A small family forcing all invertibles into the identity components -/
namespace WeakUnits.Theta
open Site

open Pasting (Arrow Simp Map simplex)
variable {C : Cat} {X Y Z T : Pre C} {K L M : Simp} {x y : C.Obj} {n m k : Nat}

namespace Positive
open Strings Collapse.Wreath
variable {D : Cat} {W : Wide C} {V : Wide D} {F : Index V W}

namespace Outer
noncomputable section
open Pasting (KanFibration KanObject TrivialFibration)
open Pasting.Arc (Still Rel atEnd)
open Boundary
variable {X : Pre (wreath C)} {Z : Simp} {A : Boundary (restrict W.step X) Z}

open SmallObject
open Entire.Generated (Presentation Request Hit)
open Transport (Four)
open Disks (pair globes)
namespace GlobeInverse
variable {T Y : Pre (theta n)} {R : Simp} {B : Boundary (restrict (site n) T) Z}

abbrev Codes (n : Nat) := Entire.Generated.Presentation (theta n) (Bool × Bool)

def marks (T : Pre (theta n)) : Marks (globes n) T where
  has := Has n T (closed _ T)

def test (P : Codes n) : Test (theta n) :=
  ⟨P.obj,_,(marks P.obj).inclusion,(marks P.obj).mono⟩

theorem accepts (k : Rezk T) (s : Transform Y T) : (marks Y).Accepts s := by
  rintro ⟨i,y,h⟩
  exact saturated k i _ (send (B := closed _ Y) s (closed (site n) T) i y h)

theorem all (k : Rezk T) {m} (s : (Y.maps T).obj m) : ((marks Y).valid T).has s := by
  let u : Arrow 0 m := Arrow.pick 0
  apply (marks Y).reflects u
  let r := (Y.maps T).act u s
  change ((marks Y).valid T).has r
  rw [← Transform.plain_forget r]
  intro a
  exact (congrArg (Transform.forget r |>.val _).app
    ((Y.obj _).constant_zero a.2.val)).symm ▸ accepts k (Transform.forget r) a

theorem valid (k : CompleteSegal T) (P : Codes n) :
    TrivialFibration ((test P).inc.into T) := by
  intro K U V i p b e
  exact (marks P.obj).relative_extension
    (Disks.tests k.fibrant.injective k.complete.tests) i p b e (fun _ _ => all k.complete _)

theorem criterion (k : B.Good (Support.thetaSystem n))
    (l : ∀ P : Codes n, Extends (test P).inc T) : Contains T B := by
  intro i x h
  obtain ⟨D,r⟩ := finite k i x h
  let P : Codes n := Entire.Generated.image D
  let p : Transform P.obj T := Entire.Generated.embed D
  obtain ⟨y,a,e⟩ := r (Y := P.obj) (closed _ P.obj) p
    (Entire.Generated.mono D) (Entire.Generated.hit D)
  obtain ⟨q,w⟩ := l P p
  have z : (marks P.obj).Accepts p := w ▸ (marks P.obj).restriction q
  exact e ▸ z ⟨i,y,a⟩

end GlobeInverse
end
end Outer

end Positive
end WeakUnits.Theta
