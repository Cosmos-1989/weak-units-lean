module
public import WeakUnits.RowSpineFilling

@[expose] public section

/-! # The complete cone over all incidences of a row, in marked positive diagrams -/
namespace WeakUnits.Cells.Native.ModelFor.Spine
open Theta Theta.Site Theta.Strings Theta.Collapse.Wreath Theta.Positive
open Rect (block uniform)
open Rect.Prolong.Tables (Names Face sub)
open Row (ord)
open Labels.Arrays (admissible)
open Unital.Blocks (pick)
open Unital.Extension.Pin (unitStep)
open Disks (globes)
noncomputable section
variable {B : Type} {n d w m : Nat} {S : Signature B d w} {L : Layer S}
    {V : Tower w L.next n} {j : d < w} {a : B} {s t : (theta n).Obj}
open Cells.Native.Globular (Model Arrow)
open ModelFor.Horizontal (face diagram marks)
variable {X : Model (n+1)} {l : Nat}
variable {P : Space (site n)} {D : Marking (globes n) P}
    (v : Fin (m+1) → Leg D X 0) (e : Fin m → Leg D X 1)
    (a₀ : ∀ i, (e i).seq (face X (pick (0 : Fin 2))) = v i.castSucc)
    (a₁ : ∀ i, (e i).seq (face X (pick (1 : Fin 2))) = v i.succ)
def assemble : Leg D X m where
  map := {
    val := fun t => ⟨fun x => fill v e a₀ a₁ (t := t) x,fun g x => simplicial v e a₀ a₁ g x⟩
    natural := fun g h x => shape v e a₀ a₁ g h x }
  keep := by
    intro j u h
    apply (marked (X := X) (m := m) (j := j) _).mpr
    intro i
    exact (congrArg (fun t => (marks X 1).has j t)
      ((exists_at v e a₀ a₁ u).choose_spec.2 i)).mpr ((e i).keep j u h)

include a₀ a₁

theorem at_vertex (i : Fin (m+1)) : (assemble v e a₀ a₁).seq (face X (pick i)) = v i := by
  apply Marking.Hom.ext
  exact Mor.ext fun _ _ u => (act_seq (assemble v e a₀ a₁) (pick i) u).symm.trans
    ((exists_at v e a₀ a₁ u).choose_spec.1 i)

theorem at_edge (i : Fin m) : (assemble v e a₀ a₁).seq (face X (unitStep i)) = e i := by
  apply Marking.Hom.ext
  exact Mor.ext fun _ _ u => (act_seq (assemble v e a₀ a₁) (unitStep i) u).symm.trans
    ((exists_at v e a₀ a₁ u).choose_spec.2 i)

theorem unique_lift (f : Leg D X m)
    (p : ∀ i, f.seq (face X (pick i)) = v i) (q : ∀ i, f.seq (face X (unitStep i)) = e i) :
    f = assemble v e a₀ a₁ :=
  joint (fun i => (p i).trans (at_vertex v e a₀ a₁ i).symm)
    (fun i => (q i).trans (at_edge v e a₀ a₁ i).symm)

end
end WeakUnits.Cells.Native.ModelFor.Spine
