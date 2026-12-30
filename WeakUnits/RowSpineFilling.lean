module
public import WeakUnits.RowSpineTests

@[expose] public section

/-! # The unique string varies naturally with simplices and positive shapes -/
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
include a₀ a₁ in
theorem exists_at {d} (x : (P.obj t).obj d) :
    ∃ y : Value X m t,
      (∀ i, vertexAt i y = ((v i).map.val t).app x) ∧
      (∀ i, edgeAt i y = ((e i).map.val t).app x) :=
  build_row X t _ _ (fun i => leg_eq (pick (0 : Fin 2)) (a₀ i) x)
    (fun i => leg_eq (pick (1 : Fin 2)) (a₁ i) x)

def fill (a₀ : ∀ i, (e i).seq (face X (pick (0 : Fin 2))) = v i.castSucc)
    (a₁ : ∀ i, (e i).seq (face X (pick (1 : Fin 2))) = v i.succ) {d}
    (x : (P.obj t).obj d) : Value X m t :=
  (exists_at v e a₀ a₁ x).choose

include a₀ a₁

theorem simplicial {d k} (g : Pasting.Arrow d k) (x : (P.obj t).obj k) :
    fill v e a₀ a₁ ((P.obj t).act g x) = fill v e a₀ a₁ x := by
  apply unique
  · intro i
    exact (exists_at v e a₀ a₁ _).choose_spec.1 i |>.trans
      ((((v i).map.val t).natural g x).trans ((exists_at v e a₀ a₁ x).choose_spec.1 i).symm)
  · intro i
    exact (exists_at v e a₀ a₁ _).choose_spec.2 i |>.trans
      ((((e i).map.val t).natural g x).trans ((exists_at v e a₀ a₁ x).choose_spec.2 i).symm)

theorem shape {d} (g : (theta n).hom s t) (p : (site n).has g) (x : (P.obj t).obj d) :
    fill v e a₀ a₁ ((P.act g p).app x) =
      ((Row.horizontal (X.val.nerve PUnit.unit) m).act g p).app (m := 0) (fill v e a₀ a₁ x) := by
  apply unique (X := X) (m := m) (t := s)
  · intro i
    refine ((exists_at v e a₀ a₁ _).choose_spec.1 i).trans (((v i).map.natural g p x).trans ?_)
    exact ((face X (pick i)).map.natural (n := 0) g p (fill v e a₀ a₁ x) |>.trans
      (congrArg (((Row.horizontal (X.val.nerve PUnit.unit) 0).act g p).app (m := 0))
        ((exists_at v e a₀ a₁ x).choose_spec.1 i))).symm
  · intro i
    refine ((exists_at v e a₀ a₁ _).choose_spec.2 i).trans (((e i).map.natural g p x).trans ?_)
    exact ((face X (unitStep i)).map.natural (n := 0) g p (fill v e a₀ a₁ x) |>.trans
      (congrArg (((Row.horizontal (X.val.nerve PUnit.unit) 1).act g p).app (m := 0))
        ((exists_at v e a₀ a₁ x).choose_spec.2 i))).symm

end
end WeakUnits.Cells.Native.ModelFor.Spine
