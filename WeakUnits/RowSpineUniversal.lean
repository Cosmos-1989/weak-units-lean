module
public import WeakUnits.RowSpineLift

@[expose] public section

/-! # The strict row cone satisfies the Segal universal property, including lengths zero and one -/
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
open ModelFor.Horizontal (atLevel alongFace)
variable {U : Model n}
theorem separate {p q : Arrow U (atLevel X m)}
    (a : ∀ i : Fin (m+1), p.seq (alongFace X (pick i)) = q.seq (alongFace X (pick i)))
    (b : ∀ i : Fin m, p.seq (alongFace X (unitStep i)) = q.seq (alongFace X (unitStep i))) :
    p = q := by
  apply asLeg_inj
  apply joint
  · exact fun i => (asLeg_face p (pick i)).symm.trans
      ((congrArg asLeg (a i)).trans (asLeg_face q _))
  · exact fun i => (asLeg_face p (unitStep i)).symm.trans
      ((congrArg asLeg (b i)).trans (asLeg_face q (unitStep i)))

variable (v : Fin (m+1) → Arrow U (atLevel X 0)) (e : Fin m → Arrow U (atLevel X 1))
    (a₀ : ∀ i, (e i).seq (alongFace X (pick (0 : Fin 2))) = v i.castSucc)
    (a₁ : ∀ i, (e i).seq (alongFace X (pick (1 : Fin 2))) = v i.succ)
include a₀ a₁

theorem restrict_vertex (i : Fin (m+1)) :
    (strict v e a₀ a₁).seq (alongFace X (pick i)) = v i := by
  apply asLeg_inj
  rw [asLeg_face,decoded]
  exact at_vertex (fun j => asLeg (v j)) (fun j => asLeg (e j))
    (fun j => (asLeg_face (e j) (pick (0 : Fin 2))).symm.trans (congrArg asLeg (a₀ j)))
    (fun j => (asLeg_face (e j) (pick (1 : Fin 2))).symm.trans (congrArg asLeg (a₁ j))) i

theorem restrict_edge (i : Fin m) :
    (strict v e a₀ a₁).seq (alongFace X (unitStep i)) = e i := by
  apply asLeg_inj
  rw [asLeg_face,decoded]
  exact at_edge (fun j => asLeg (v j)) (fun j => asLeg (e j))
    (fun j => (asLeg_face (e j) (pick (0 : Fin 2))).symm.trans (congrArg asLeg (a₀ j)))
    (fun j => (asLeg_face (e j) (pick (1 : Fin 2))).symm.trans (congrArg asLeg (a₁ j))) i

theorem universal (p : Arrow U (atLevel X m))
    (s : ∀ i, p.seq (alongFace X (pick i)) = v i)
    (t : ∀ i, p.seq (alongFace X (unitStep i)) = e i) :
    p = strict v e a₀ a₁ :=
  separate (fun i => (s i).trans (restrict_vertex v e a₀ a₁ i).symm)
    (fun i => (t i).trans (restrict_edge v e a₀ a₁ i).symm)

end
end WeakUnits.Cells.Native.ModelFor.Spine
