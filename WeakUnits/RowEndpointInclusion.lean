module
public import WeakUnits.RowSpineUniversal

@[expose] public section

/-! # The positive nerve of the hom model includes as the edges over the prescribed objects -/
namespace WeakUnits.Cells.Native.ModelFor.Endpoints
open Theta Theta.Site Theta.Strings Theta.Positive
open Cells.Native.Globular (Model Arrow)
open ModelFor.Horizontal (root face marks atLevel alongFace)
open ModelFor.Spine (zero Leg vertexAt)
open Unital.Blocks (pick)
open Disks (globes)
noncomputable section
variable {n : Nat} {A : Layer (initial (n+1))} {W : Tower (n+1) A.next n} {h : 0 < n+1}
    (r : (Tower.step h A W).Recursive)
    {x y z : A.X PUnit.unit} {s t : (theta n).Obj}
    {P : Space (site n)} {D : Marking (globes n) P}
def constant (x : A.X PUnit.unit) : Leg D (root r) 0 where
  map := {
    val := fun t => ⟨fun _ => zero W t x,fun _ _ => rfl⟩
    natural := fun _ _ _ => String.ext (fun _ _ => rfl) (fun i => Fin.elim0 i) }
  keep _ _ _ i := Fin.elim0 i

theorem marked (k : Fin n) (u : (W.system.atShape ((globes n).upper k)).X (bd x y)) :
    (marks (root r) 1).has k (String.bead (N := W.system) u) ↔
      (W.marks (bd x y)).has k u := by
  refine (Rows.column_test (V := W) PUnit.unit (m := 1) h k _).trans ?_
  refine ⟨fun e => e (0 : Fin 1),fun e i => ?_⟩
  obtain rfl : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
  exact e

def includeEdge (u : Marking.Hom D (W.marks (bd x y))) : Leg D (root r) 1 where
  map := {
    val := fun t => ⟨fun w => String.bead (N := W.system) (x := t) (b := bd x y)
      ((u.map.val t).app w),fun g w =>
        congrArg (String.bead (N := W.system) (x := t) (b := bd x y)) ((u.map.val t).natural g w)⟩
    natural := by
      intro s t k g p w
      exact (congrArg (String.bead (N := W.system) (x := s) (b := bd x y))
        (u.map.natural g p w)).trans (String.up h _ g p).symm }
  keep k t e := (marked r k _).mpr (u.keep k t e)

theorem left (u : Marking.Hom D (W.marks (bd x y))) :
    (includeEdge r u).seq (face (root r) (pick (0 : Fin 2))) = constant r x :=
  Marking.Hom.ext (Mor.ext fun _ _ _ => String.ext (fun _ _ => rfl) (fun i => Fin.elim0 i))

theorem right (u : Marking.Hom D (W.marks (bd x y))) :
    (includeEdge r u).seq (face (root r) (pick (1 : Fin 2))) = constant r y :=
  Marking.Hom.ext (Mor.ext fun _ _ _ => String.ext (fun _ _ => rfl) (fun i => Fin.elim0 i))

end
end WeakUnits.Cells.Native.ModelFor.Endpoints
