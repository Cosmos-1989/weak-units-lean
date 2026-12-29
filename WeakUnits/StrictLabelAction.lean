module
public import WeakUnits.FiveLabelSquares

@[expose] public section

/-! # Transport of all five strict squares through the same comparison -/

namespace WeakUnits.Tamsamani.Named
open Transfer Coordinates
open Recursive (inverse forth)
open Recursive.Essential (Obj Eqv eqv_map)
open Theta (Pre Transform theta)
open Theta.Positive.Rect renaming product → grid
open Theta.Positive.Rect.Tuple (designate object_equiv)
open Theta.Direct.Grid.Fibres (Bridge Globes)
open Tamsamani.Fibres (Link Arrow)
open Theta.Positive.Outer (ob)
open Theta.Positive.Rect (rho)
open Cells (StrictMap)
noncomputable section

open Theta.Positive.Outer.Action (hom)
open Recursive.Essential (pair)
open Cells
open Theta.Direct (ThetaAction GlobeLabels Names Reads rooms)

open Theta.Collapse.Wreath (susp)
variable {U V : Four.{0}} {P Q : Pre (theta 4)} {X Y : Space.{0} 4}

variable {p : Stage P X} {q : Stage Q Y} {f : Transform P Q} {g : Hom X Y}
    {l : Theta.Direct.GlobeLabels U P} {r : Theta.Direct.GlobeLabels V Q} {u : StrictMap U V}

theorem transfer (s : Map p q f g) (e : ThetaAction l r u f) :
    SetAction (all p l) (all q r) u g := by
  obtain ⟨e₀,e₁,e₂,e₃,e₄⟩ := e
  let a := start s
  have h₀ : a.Respects (onObjects u.obj) l.l₀ r.l₀ := fun _ => e₀
  let b := a.next h₀
  have h₁ : b.Respects u.one l.l₁ r.l₁ := by
    intro i x
    exact a.theta_eq h₀ i _ _ _ (e₁ i x)
  let c := b.next h₁
  have h₂ : c.Respects u.two l.l₂ r.l₂ := by
    intro i x
    refine b.theta_eq h₁ i _ _ _ ?_
    exact a.theta_eq h₀ _ _ _ _ (e₂ i x)
  let d := c.next h₂
  have h₃ : d.Respects u.three l.l₃ r.l₃ := by
    intro i x
    refine c.theta_eq h₂ i _ _ _ ?_
    refine b.theta_eq h₁ _ _ _ _ ?_
    exact a.theta_eq h₀ _ _ _ _ (e₃ i x)
  let w := d.next h₃
  have h₄ : w.Respects u.four l.l₄ r.l₄ := by
    intro i x
    refine d.theta_eq h₃ i _ _ _ ?_
    refine c.theta_eq h₂ _ _ _ _ ?_
    refine b.theta_eq h₁ _ _ _ _ ?_
    exact a.theta_eq h₀ _ _ _ _ (e₄ i x)
  refine ⟨a.natural h₀ .unit,?_,?_,?_,?_⟩
  · exact fun i x => a.sets_eq h₀ i _ _ _ (b.natural h₁ i x)
  · exact fun i x => a.sets_eq h₀ i.wall _ _ _ (b.sets_eq h₁ i _ _ _ (c.natural h₂ i x))
  · exact fun i x => a.sets_eq h₀ i.wall.wall _ _ _ (b.sets_eq h₁ i.wall _ _ _
      (c.sets_eq h₂ i _ _ _ (d.natural h₃ i x)))
  · exact fun i x => a.sets_eq h₀ i.wall.wall.wall _ _ _ (b.sets_eq h₁ i.wall.wall _ _ _
      (c.sets_eq h₂ i.wall _ _ _ (d.sets_eq h₃ i _ _ _ (w.natural h₄ i x))))

end
end WeakUnits.Tamsamani.Named
