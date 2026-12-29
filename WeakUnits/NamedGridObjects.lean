module
public import WeakUnits.DiscreteNaturality
public import WeakUnits.UnitComponents

@[expose] public section

/-! # Transporting individual Θ labels to the Tamsamani object -/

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
variable {n : Nat} {U V : Pre (grid (n+1))} {P Q : Pre (theta (n+1))}
  {X Y : Space.{0} (n+1)}

/-- A simultaneous comparison of one Θ fibre and one discrete fibre
through the same complete grid. -/
structure Stage {n : Nat} (P : Pre (theta n)) (X : Space.{0} n) where
  boxes : Pre (grid n)
  rect : Bridge P boxes
  link : Link boxes X

abbrev Vertex {n : Nat} (P : Pre (theta n)) := (P.obj (theta n).pt).obj 0

variable (p : Stage P X)

def lift (x : Vertex P) : Obj p.link.row :=
  Classical.choose (p.link.chart.obj_onto (designate (rho n) p.rect.map x))

theorem lift_value (x : Vertex P) :
    p.link.chart.obj (lift p x) = designate (rho n) p.rect.map x :=
  Classical.choose_spec (p.link.chart.obj_onto _)

def read (x : Vertex P) : Obj X := p.link.vertex (lift p x)

theorem vertex_iff (x y : Obj p.link.row) :
    Eqv X (p.link.vertex x) (p.link.vertex y) ↔
      (p.boxes.obj (0,(grid n).pt)).cls (p.link.chart.obj x) =
        (p.boxes.obj (0,(grid n).pt)).cls (p.link.chart.obj y) := by
  apply Iff.trans _ (p.link.chart.object_iff p.rect.folded x y)
  refine ⟨fun h => ?_,eqv_map p.link.name⟩
  have w := eqv_map (inverse p.link.iso) h
  exact (forth p.link.iso (dobj p.link.row x)) ▸
    (forth p.link.iso (dobj p.link.row y)) ▸ w

theorem read_iff (x y : Vertex P) :
    Eqv X (read p x) (read p y) ↔ Pasting.ConnectedBy (P.obj (theta _).pt) x y := by
  unfold read
  rw [vertex_iff, lift_value, lift_value, Pasting.connectedBy_iff]
  have d := object_equiv (rho n) p.rect.map p.rect.equiv (grid n).pt
  exact ⟨d.one,congrArg (Theta.Positive.Rect.Tuple.atObject (rho n) p.rect.map _).components⟩

theorem hits (y : Obj X) : ∃ x, Eqv X (read p x) y := by
  obtain ⟨t,rfl⟩ := p.link.vertices.2 y
  obtain ⟨x,h⟩ := (object_equiv (rho n) p.rect.map p.rect.equiv
    (grid n).pt).onto (p.link.chart.obj t)
  exact ⟨x,(vertex_iff p _ _).mpr ((congrArg _ (lift_value p x)).trans h)⟩

end
end WeakUnits.Tamsamani.Named
