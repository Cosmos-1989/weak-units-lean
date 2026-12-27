module
public import WeakUnits.VertexEvaluation

@[expose] public section

/-! # Simultaneous evaluation at the vertices is a fibration -/

namespace WeakUnits.Rezk.Kan.MG
open Tamsamani Transfer
noncomputable section
open Classical
universe u v w z
variable {n m k l : Nat} {p q r : Shape n}
namespace VertexEvaluation
open CSS (row rowMap)
open Rows (act)
variable {X Y : Space.{1} 1}

theorem gather_square (X : Space.{1} 1) (m : Nat) :
    (evaluation X m).comp (gather X m) = (element X m).comp (restrict (boundary m) X) :=
  Hom.ext fun x => Hom.ext fun y =>
    X.comp (op (Delta.drop _)) (op (Delta.point y.1)) y.2.2 (Delta.ident _) x

theorem scatter_at (X : Space.{1} 1) (i : Fin (m+1)) :
    ((gather X m).comp (restrict (pick i) X)).comp (evaluateRow X 0) = coordinate X i := by
  rw [gather_at]
  exact congrArg (Hom.comp (coordinate X i)) (row_id X 0)

theorem evaluated_at (X : Space.{1} 1) (i : Fin (m+1)) :
    ((restrict (boundary m) X).comp (restrict (pick i) X)).comp (evaluateRow X 0) =
      ((evaluateRow X m).comp (evaluation X m)).comp (coordinate X i) := by
  change (restrict ((pick i).comp (boundary m)) X).comp _ = _
  rw [at_point]
  exact eval_act X _

theorem fibration (h : Fibrant X) (m : Nat) : FibreMap (evaluation X m) := by
  intro t c a b e
  have j : (a.comp (element X m)).comp (restrict (boundary m) X) =
      (incl _).comp (b.comp (gather X m)) :=
    (congrArg (Hom.comp a) (gather_square X m).symm).trans
      (congrArg (fun u => Hom.comp u (gather X m)) e)
  obtain ⟨w,l,r⟩ := (mono_power (mono m) h).zero t c _ _ j
  refine ⟨w.comp (evaluateRow X m),(congrArg (fun u => Hom.comp u (evaluateRow X m)) l).trans
    (congrArg (Hom.comp a) (row_id _ _)),Hom.ext ?_⟩
  intro p k x
  funext i
  let d := (restrict (pick i) X).comp (evaluateRow X 0)
  exact (app_eq (evaluated_at X i) (w.app x)).symm.trans
    ((congrArg d.app (app_eq r x)).trans (app_eq (scatter_at X i) (b.app x)))

end VertexEvaluation
end
end WeakUnits.Rezk.Kan.MG
