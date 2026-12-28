module
public import Geometry.UniversalAmalgamation

@[expose] public section

/-! # Theorem 1.3 on the iterated wreath site for arbitrary free skeletons -/

namespace WeakUnits.Geometry.Sites
open CategoryTheory Opposite Limits
open scoped Simplicial
noncomputable section
open Theta Theta.Site

open Theta.Positive

open Theta.NerveStep
namespace FreeAttachment
variable {n : ℕ} {I : Type} {A B : SetPre (theta n)} {z y : (theta n).Obj}
variable {l : NatMap A B} {t : I → B.obj z}
    (h : GlobularTest.Pastes (Support.thetaSystem n) z l t)

open Rewriting.Computad Rewriting.Computad.HorizontalScreen
open Theta.GlobularTest

/-- At each stage one first fixes the boundary data.  The source of
the comparison then works for all solutions of the free extension
problem, including noncanonical choices at the lower stages. -/
structure Theorem : Prop where
  first : ∀ (O E : Type) (a : E → Bool → O),
    Universal (A := discrete (theta 4) O) faces₁ a
  second : ∀ {O E : Type} {a : E → Bool → O} {L : SetPre (theta 4)}
    {l : NatMap (discrete (theta 4) O) L} {t : E → L.obj disk₁}, Free faces₁ l t a →
    ∀ (B : Type) (b : B → Bool → L.obj disk₁),
    GlobularTest.Positive faces₁ l b → Universal faces₂ b
  third : ∀ {O E : Type} {a : E → Bool → O} {L : SetPre (theta 4)}
    {l : NatMap (discrete (theta 4) O) L} {t : E → L.obj disk₁}, Free faces₁ l t a →
    ∀ {B : Type} {b : B → Bool → L.obj disk₁}, GlobularTest.Positive faces₁ l b →
    ∀ {H : SetPre (theta 4)} {m : NatMap L H} {s : B → H.obj disk₂},
    Free faces₂ m s b → ∀ (J : Type) (c : J → Bool → H.obj disk₂),
    Admissible row faces₂ l m c → Universal faces₃ c

theorem theorem_1_3 : Theorem :=
  let g := Rewriting.IntrinsicTower.tower
  ⟨fun O E a => universal (g.first O E a),
    fun k B b r => universal (g.second k B b r),
    by
      intro O E a L l t k B b r H f v m J c s
      exact universal (g.third k r m J c s)⟩

end FreeAttachment
end
end WeakUnits.Geometry.Sites
