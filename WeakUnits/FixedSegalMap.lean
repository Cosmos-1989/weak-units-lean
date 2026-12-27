module
public import WeakUnits.FixedSpineFamilies

@[expose] public section

/-! # The Segal map on strict vertex fibres is a trivial fibration -/

namespace WeakUnits.Rezk.Kan.MG
open Tamsamani Transfer
noncomputable section
open Classical
universe u v w z
variable {n m k l : Nat} {p q r : Shape n}
namespace FixedSpine
open CSS (row rowMap spine)
open Rows (act)
variable {X Y : Space.{1} 1} {T : Space.{1} 0} {a : Tuple X m} {d : Delta n m}

theorem assemble (d : CSS.Complete X) (A : Part T)
    (g : Hom A.obj (fibre X a)) (h : Hom T (edges a))
    (e : g.comp (segalMap a) = (incl A).comp h) :
    ∃ u : Hom T (layer X m), (incl A).comp u = g.comp (underlying a) ∧
      (u.comp (element X m)).comp (restrict (incl (spine m)) X) = enclose (glue h) := by
  let j := (g.comp (underlying a)).comp (element X m)
  have sq : j.comp (restrict (incl (spine m)) X) = (incl A).comp (enclose (glue h)) := by
    refine (square g).trans ?_
    rw [e]
    rfl
  obtain ⟨w,l,r⟩ := (((CSS.tests _).mp d).2.1 m).lifts T A j (enclose (glue h))
    (fun t => app_eq sq t)
  refine ⟨w.comp (evaluateRow X m),?_,?_⟩
  · have el : (incl A).comp w = j := Hom.ext l
    exact (congrArg (fun v => Hom.comp v (evaluateRow X m)) el).trans
      (congrArg (Hom.comp (g.comp (underlying a))) (row_id X m))
  exact (congrArg (fun v => Hom.comp v (restrict (incl (spine m)) X))
    (congrArg (Hom.comp w) (elem_id X m))).trans (Hom.ext r)

theorem lifts (d : CSS.Complete X) (a : Tuple X m) : Lifts (segalMap a) := by
  intro T A g h e
  obtain ⟨u,l,r⟩ := assemble d A g h (Hom.ext e)
  let w : Hom T (fibre X a) := {
    app t := ⟨u.app t,over h u r t⟩
    nat b s t := Subtype.ext (u.nat b s t) }
  exact ⟨w,fun t => Subtype.ext (app_eq l t),fun t => funext fun i =>
    Subtype.ext (at_edge h u r t i)⟩

theorem trivial (d : CSS.Complete X) (a : Tuple X m) : Trivial (segalMap a) :=
  TupleFrame.trivial_iff.mpr (lifts d a)

theorem input (d : CSS.Complete X) : One.Input X :=
  fun _ a => pc_bijective (lifts d a) ()

theorem strict (d : CSS.Complete X) (a : Tuple X m) (y : Fin m → One.Cells X 1)
    (matching : ∀ i, One.vertices (y i) = a ∘ (spineEdge i).app) :
    ∃ x : One.Cells X m, One.vertices x = a ∧ (∀ i, One.res (spineEdge i) x = y i) ∧
      ∀ z : One.Cells X m, One.vertices z = a → (∀ i, One.res (spineEdge i) z = y i) → z = x :=
  One.strict_segal (input d) a y matching

end FixedSpine
end
end WeakUnits.Rezk.Kan.MG
