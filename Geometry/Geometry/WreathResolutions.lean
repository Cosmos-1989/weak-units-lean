module
public import Geometry.WreathInclusion
public import Geometry.SmallLifting
public import WeakUnits.SingleThetaSection

@[expose] public section

/-! # Common resolutions of diagrams of Mathlib simplicial presheaves -/
namespace WeakUnits.Geometry.Localization.Wreath.Resolution
open CategoryTheory Opposite Categories
open scoped Simplicial WeakUnits.Geometry.Sites
open Ordinary (Relative RelFun Change Zigzag)
open Sites (thetaModels intrinsic chooseIntrinsic)
noncomputable section
universe i j
variable {n : ℕ} {I : Relative.{i,j}}
open Theta.Positive (Theory)
open Theta.Positive.Rect.Direct (category)
open Theta.Positive.CommonSpan (zigzag_trivial)
variable {C : Theta.Cat} {P : ObjectProperty (Sites.Full C)} {M : Theta.Pre C → Prop}

def Lifts {A B : RelFun I (Sites.models P)} (p : Change A B) :=
  ∀ x t, Small.Trivial ((p.val x).hom.app t)

def Resolves (A B : RelFun I (Sites.models P)) :=
  ∃ (H : RelFun I (Sites.models P)) (p : Change H A) (q : Change H B), Lifts p ∧ Lifts q

variable (d : Sites.Describes P M) (t : Theory M)

def display : RelFun (category M) (Sites.models P) where
  obj := d.write.obj
  map := d.write.map
  one := d.write.one
  mul := d.write.mul
  weak f h := d.write.weak _ ((Theta.Positive.CommonSpan.weak_iff t f).mp h)

def read : RelFun (Sites.models P) (category M) where
  obj := d.parse.obj
  map := d.parse.map
  one := d.parse.one
  mul := d.parse.mul
  weak f h := (Theta.Positive.CommonSpan.weak_iff t _).mpr (d.parse.weak f h)

theorem roundtrip : (read d t).follow (display d t) = .identity _ := d.right

def send {A B : RelFun I (category M)} (e : Change A B) :
    Change (A.follow (display d t)) (B.follow (display d t)) where
  val x := (display d t).map (e.val x)
  weak x := (display d t).weak _ (e.weak x)
  natural f := ((display d t).mul _ _).symm.trans
    ((congrArg (display d t).map (e.natural f)).trans ((display d t).mul _ _))

theorem send_lifts {A B : RelFun I (category M)} (e : Change A B)
    (h : ∀ x y, Pasting.TrivialFibration ((e.val x).val y)) : Lifts (send d t e) :=
  fun x y => (Small.trivial_iff _).mpr (h x y.unop)

theorem write (A B : RelFun I (category M)) (w : Zigzag A B) :
    Resolves (A.follow (display d t)) (B.follow (display d t)) := by
  obtain ⟨H,p,q,l,r⟩ := (zigzag_trivial t).mp w
  exact ⟨H.follow (display d t),send d t p,send d t q,send_lifts d t p l,send_lifts d t q r⟩

include d t in
theorem resolves (A B : RelFun I (Sites.models P)) : Zigzag A B ↔ Resolves A B := by
  constructor
  · intro h
    have w := write d t _ _ (h.post (read d t))
    have e (D : RelFun I (Sites.models P)) : (D.follow (read d t)).follow (display d t) = D :=
      congrArg D.follow (roundtrip d t)
    rwa [e A,e B] at w
  rintro ⟨_,p,q,_⟩
  exact .join (.rev (.step p)) (.step q)

end
end WeakUnits.Geometry.Localization.Wreath.Resolution
