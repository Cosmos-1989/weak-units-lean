module
public import Geometry.IntermediateLiftTest

@[expose] public section

/-! # The nullhomotopy and fundamental group tests read on the actual intermediate object -/
namespace WeakUnits.Geometry
open CategoryTheory Opposite
open scoped Simplicial

noncomputable section

open Theta Theta.Site Theta.Positive Theta.Positive.PureSite
open Pasting (Contraction KanObject HEquiv)
open Pasting.Fillers (Acyclic finish terminate basepoint)
open Pasting.Arc (atEnd)

namespace Extension
open Theta.Positive.PureSite.Term
open Theta.Positive.PureSite.Term.Step
variable {n r : ℕ} {P : SetPre (siteCat n)}
    {p : Cell P} {A : Step p} {Y : Pre (siteCat n)}
    {e : Fin 2 → (Theta.Site.space (full A.larger) Y).obj 0}
    {g : (Theta.Site.space A.smaller Y).obj 1}
    {h : ∀ j, (select Y (top A.smaller)).app (e j) = atEnd g j}
open RelativePaths
open Bar.Diagram.Base

theorem lift_test (t : ContinuousTest A e g h r) (k : SegalFibrant (system n) Y) :
    LiftTest A e g h r := by
  refine ⟨t,acyclic_space (A.all_intermediate e g h k),?_,?_,?_,point_fibre t,?_⟩
  · intro s c b
    exact realized_fibre c ((A.pathIso e g h).to.app b) k
  · intro s c b
    exact null_test t c ((A.pathIso e g h).to.app b)
  · intro j s c b v
    exact loop_test t j c ((A.pathIso e g h).to.app b) v
  intro s t' c d
  obtain ⟨H,w⟩ := t.independent c d
  exact ⟨H,fun b b' => w ((A.pathIso e g h).to.app b) ((A.pathIso e g h).to.app b')⟩

open Sites

structure RelativeSquare (A : Step p) : Prop where
  boundary : A.stage.sphere = (bound n).sk (peak n)
  first : Mono (transform A.stage.inclusion) ∧
    SegalSpace.equivalences (system n) (transform A.stage.inclusion)
  derived : Cobase.Derived (transform A.stage.upper) (transform A.stage.forget)
    (transform (Principal.augmentation A.stage)) (transform (Theta.Site.yoneda A.larger A.topCell).const)
  wall : transform A.stage.ends ≫ transform A.stage.upper =
    transform A.stage.wall.const ≫ transform A.stage.inclusion
  base : transform A.stage.inclusion ≫ transform (Principal.augmentation A.stage) =
    transform A.smaller.embed.const

theorem relative_square (A : Step p) : RelativeSquare A := by
  obtain ⟨m,d,w,b⟩ := Principal.pure_square A
  exact ⟨Principal.actual_boundary A,m,d,w,b⟩

end Extension
end
end WeakUnits.Geometry
