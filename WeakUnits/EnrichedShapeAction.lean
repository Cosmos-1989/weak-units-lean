module
public import WeakUnits.EnrichedFunctorData

@[expose] public section

/-! # The enriched composition law forces multiplication at every shape and at every boundary -/
namespace WeakUnits.Cells.Native.ModelFor.Enriched
open Theta Theta.Site Theta.Strings Theta.Positive
open Cells.Native.Globular (Model Arrow)
open ModelFor.Horizontal (root face marks atLevel alongFace)
open ModelFor.Spine (zero Leg vertexAt)
open Unital.Blocks (pick)
open Disks (globes)
noncomputable section
variable {n : Nat} {A : Layer (initial (n+1))} {W : Tower (n+1) A.next n} {h : 0 < n+1}
    (r : (Tower.step h A W).Recursive)
    {x y z : A.X PUnit.unit} {t : (theta n).Obj}
    {P : Space (site n)} {D : Marking (globes n) P}
open ModelFor.Horizontal (diagram)
open ModelFor.Spine (asLeg asLeg_inj asLeg_face)
open Shift.Homs (H)
variable {U T : Model n}
open ModelFor.Endpoints (hom inc)
open ModelFor.Horizontal (action pull)
open Tower (Strict)
variable {B : Layer (initial (n+1))} {V : Tower (n+1) B.next n}
    (s : (Tower.step h B V).Recursive)
open ModelFor.Endpoints (presentation)
open Shift.Homs (compose)
open RowProduct (width)
variable {r s} (F : Functor r s)
theorem shape_mul (u : (W.system.atShape t).X (bd x y))
    (v : (W.system.atShape t).X (bd y z)) :
    value F x z t ((W.system.atShape t).op (high h x y z) u v) =
    (V.system.atShape t).op (high h (F.obj x) (F.obj y) (F.obj z))
      (value F x y t u) (value F y z t v) := by
  obtain ⟨M,p,q,w,e,d⟩ := sample r u v
  have k := congrArg Shift.view (F.mult p q)
  rw [application,Shift.Homs.value,Shift.Homs.value,application,application] at k
  rw [← e,← d]
  exact congrArg (fun a : Shift.Label M V (bd (F.obj x) (F.obj z)) =>
    (a.map.val t).app (m := 0) w) k

def outer : Step (FaceMap.ident (initial (n+1))) A B where
  val _ := F.obj
  mult w := False.elim w

def step (t : (theta n).Obj) : Step (outer F).next (W.system.atShape t) (V.system.atShape t) where
  val a := value F a.src a.tgt t
  mult := by
    intro i a b c k u v
    cases k with
    | low w => exact False.elim w
    | top hi x y z =>
      have l : i = ⟨0,h⟩ := Fin.ext hi
      subst i
      exact shape_mul F u v

def system : Map (outer F).next W.system V.system where
  atShape := step F
  natural := by
    intro t u a g p v
    exact (component F a.src a.tgt).map.natural (n := 0) g p v

end
end WeakUnits.Cells.Native.ModelFor.Enriched
