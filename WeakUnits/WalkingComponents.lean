module
public import WeakUnits.WalkingCompleteness

@[expose] public section

/-! # Extending families of arrows in the components of identities -/
namespace WeakUnits.Rezk.Kan
open Tamsamani Transfer
noncomputable section
open Classical
universe u v w z
namespace MG
variable {m n k l a b c : Nat} {p q r : Shape 1}
open CSS (row rowMap spine walking origin)
open Rows (act)
variable {Z : Space.{1} 1} {T : Space.{u} 0}
namespace Pin
open Repeat
variable {A B D : Space.{0} 1} {a : Hom (row 1) A} {b : Hom (row 1) B} {i : Hom A B}

theorem over_identity (d : Spinal Z) {T : Space.{0} 0}
    (x : Hom T (layer Z 0)) :
    Over (arrow Z) (x.comp (act Z (Delta.drop 1))) := by
  let a := x.comp (act Z (Delta.drop 1))
  have j : a.comp (element Z 1) =
      (x.comp (element Z 0)).comp (restrict (rowMap (Delta.drop 1)) Z) :=
    congrArg (Hom.comp x) (act_element Z (Delta.drop 1))
  have l : Lands (maps (Hom.id (row 1)) Z) (a.comp (element Z 1)) := by
    rw [j]
    intro p k t
    rfl
  intro V b e
  have r : b.comp (restrict walk Z) = (incl V).comp (a.comp (element Z 1)) :=
    (congrArg (Hom.comp (b.comp (restrict walk Z))) (elem_id _ _)).symm.trans
      (congrArg (fun u => Hom.comp u (element Z 1)) e)
  obtain ⟨w,v,t⟩ := (test _ _ _).mp (Alternating.pinned d) _ l V b r
  exact ⟨w,v,(congrArg (fun y => Hom.comp y (evaluateRow Z 1)) t).trans
    (congrArg (Hom.comp a) (row_id _ _))⟩

theorem over_components (d : Spinal Z) (a : Hom (Simplex.disk m) (layer Z 1))
    (h : Lands (units Z) a) : Over (arrow Z) a := by
  let z : (Simplex.disk m).pt () 0 := ((),Delta.point 0)
  obtain ⟨x,k⟩ := units_iff.mp (h z)
  have v := (Simplex.retract a).trans
    (Simplex.same (X := layer Z 1) (x := a.app z) (y := identity Z x) k)
  apply (Over.path (arrow_fibre d.1) v).mpr
  let b := Simplex.fixed (Simplex.disk m) (X := layer Z 0) x
  have e : Simplex.fixed (Simplex.disk m) (X := layer Z 1) (identity Z x) =
      b.comp (act Z (Delta.drop 1)) :=
    Hom.ext fun _ => ((act Z (Delta.drop 1)).nat () (Delta.drop _) x).symm
  rw [e]
  exact over_identity d b

def gate (d : CSS.Complete Z) := land _ (arrow_lands d)

theorem gate_of (d : Spinal Z) (v : Lands (units Z) (arrow Z)) :
    Trivial (land _ v) := by
  apply Simplex.trivial
  intro m U a b e
  obtain ⟨w,l,r⟩ := over_components d (b.comp (incl _)) (fun x => (b.app x).property) U a
    (congrArg (fun h => Hom.comp h (incl (units Z))) e)
  exact ⟨w,l,Hom.ext fun x => Subtype.ext (app_eq r x)⟩

theorem gate_trivial (d : CSS.Complete Z) : Trivial (gate d) :=
  gate_of (spinal d) (arrow_lands d)

end Pin

end MG

end
end WeakUnits.Rezk.Kan
