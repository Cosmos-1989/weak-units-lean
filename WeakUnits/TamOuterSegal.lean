module
public import WeakUnits.TamSpineTest

@[expose] public section

/-! # Reconstructing the outer Segal condition from the named fibres -/

namespace WeakUnits.Tamsamani.Coordinates
open Theta (Cat Pre Transform InjectiveFibrant)
open Theta.Site (object_kan)
open Theta.Positive.Rect (delta)
open Theta.Positive.Rect renaming product → grid
open Pasting (Arrow Simp Map HEquiv SimpIso TrivialFibration KanObject Truncated)
noncomputable section
variable {m n k l r : Nat} {p q s : Shape n} {X Y Z : Space.{0} n}
    {U V W : Pre (grid n)}

open Transfer
open Theta.Positive.Rect.Tuple renaming Points → Pts, fibre → EF, atVertex → nodeAt
open Theta.Positive.Rect.Prolong.Full.InnerIndex (lane laneMap move)
variable {A B : Space.{0} (n+1)} {S T : Pre (grid (n+1))}

open Recursive.Essential (Obj FibreDK Input Diagram fibre_comp fibre_cancel_right)
open Theta.Positive.Rect.Multi (Fold TopHoms Onto OnHoms recognize truncated truncated_iff)

open Recursive.Essential (layerMap)
open Theta.Positive.Row (fibrantModel fibrantMap replace replace_fibrant replace_equiv)
open Theta.Positive.Rect.Multi

namespace Completion

open Theta.Positive.Rect.Tuple (coords coordinates_kan place entry projectNodes project_kan separate)
open Theta.Positive.Rect.Prolong (read Segal)
open Theta.Positive.Rect.Prolong.Full renaming rows → asRows
open Pasting.Families (pi)
variable (f : Hom A (view S))

theorem named_cover (r : RowTests f) (m : Nat) (t : (grid n).Obj)
    (x : (pi (fun _ : Fin (m+1) => S.obj (0,t))).obj 0) :
    ∃ a : Tuple A m, (pi (fun _ : Fin (m+1) => S.obj (0,t))).cls (place S t (named f a)) =
      (pi (fun _ : Fin (m+1) => S.obj (0,t))).cls x := by
  obtain ⟨a,h⟩ := Classical.skolem.mp (fun i => (r.names t).onto (x i))
  refine ⟨a,Pasting.Families.equal (fun _ => object_kan r.injective _) ?_⟩
  intro i
  exact (congrArg (S.obj (0,t)).cls
    ((S.obj (0,t)).constant_zero (entry S t (object S (f.app (a i))))).symm).trans (h i)

theorem segal_outer (r : RowTests f) (g : Globular A) (h : Input A) : Segal (asRows S) := by
  intro m t
  have k : KanObject (pi (fun _ : Fin (m+1) => S.obj (0,t))) :=
    Pasting.Families.kan (fun _ => object_kan r.injective _)
  refine Pasting.MappingPath.by_fibres (coords S m t) (projectNodes S m t)
    (f := read (asRows S) m t) (g := Pasting.identity _) (fun _ => rfl)
    (coordinates_kan r.injective m t) (project_kan r.injective m t) k k
    ⟨Pasting.identity _,.refl _,.refl _⟩ ?_
  intro x
  obtain ⟨a,e⟩ := named_cover f r m t x
  apply (Pasting.Over.component_iff (coords S m t) (projectNodes S m t)
    (f := read (asRows S) m t) (g := Pasting.identity _) (fun _ => rfl)
    (coordinates_kan r.injective m t) (project_kan r.injective m t) e).mp
  exact HEquiv.cancel_right (HEquiv.of_iso (separate S (named f a) t)) (spine_test f r g h a t)

theorem closed {R : Completion n} (s : Stable R) (c : Comparison R)
    (g : Globular A) (h : Diagram A) : InnerClosed (R.rows A) := by
  have r := rowTests s c g h
  exact ⟨⟨r.injective,rows_zero s g,segal_outer _ r g h.1⟩,fun m => (r.layers m).1⟩

end Completion
end
end WeakUnits.Tamsamani.Coordinates
