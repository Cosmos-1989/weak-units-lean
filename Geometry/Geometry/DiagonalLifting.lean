module
public import Geometry.DiagonalAdjunction
public import WeakUnits.SpineFromHorns

@[expose] public section

/-! # Transferring relative lifting problems for diagrams discrete in the vertical direction -/

namespace WeakUnits.Geometry.Rectangular
open CategoryTheory Opposite Tamsamani
open scoped Simplicial
noncomputable section
universe u v
open Rezk.Kan hiding cut
open Tamsamani.Transfer (Part)
open Large (simplex delta encode decode)
open Joyal (IsoEdge isoEdge_id)
open Joyal.Alternating (cut cut_id cut_comp cut_map)
open MonoidalCategory MonoidalClosed
variable {m n k l r : ℕ}

variable {A B C : Space.{0} 1} {X Y Z : SSet.{1}} {p : X ⟶ Y}
open Rezk.Kan.CSS (row spine walking origin)
open Rezk.Kan.MG.Inner (horn)

def Thin (B : Space.{0} 1) :=
  ∀ z : B.pt (0,()) 1, ∃ x : (diag B) _⦋0⦌, (diag B).σ 0 x = vertical z

theorem thin_row (n : ℕ) : Thin (row n) :=
  fun z => ⟨⟨z⟩,ULift.ext (Delta.ext fun _ =>
    congrArg z.app (Subsingleton.elim (α := Fin 1) _ _))⟩

theorem thin_part (U : Part B) (h : Thin B) : Thin U.obj := by
  intro z
  obtain ⟨y,w⟩ := h z.val
  refine ⟨(diag U.obj).δ 0 (vertical z),?_⟩
  have e : (diag B).σ 0 ((diag B).δ 0 (vertical z.val)) = vertical z.val := by
    rw [← w]
    exact congrArg ((diag B).σ 0) (SSet.δ_comp_σ_self_apply (S := diag B) (0 : Fin 1) y)
  exact ULift.ext (Subtype.ext (congrArg ULift.down e))

theorem Thin.all (h : Thin B) (f : diag B ⟶ X) : Respects f := by
  intro z
  obtain ⟨x,e⟩ := h z
  rw [← e]
  exact (isoEdge_id (X := diag B) x).map f

theorem lift_from_diag (U : Part B) (d : Thin B)
    (h : HasLiftingProperty (onDiag (incl U)) p) : Lift U (map p) := by
  intro a b e
  have w : CategoryTheory.CommSq (read a) (onDiag (incl U)) p (read b) :=
    ⟨congrArg read e⟩
  refine ⟨write w.lift (d.all _),read_injective ?_,read_injective ?_⟩
  · rw [read_pre,read_write,w.fac_left]
  rw [read_post,read_write,w.fac_right]

theorem lift_diag (U : Part B) (d : Thin B)
    (h : Lift U (map p)) : HasLiftingProperty (onDiag (incl U)) p := by
  constructor
  intro a b sq
  have e : (write a ((thin_part U d).all _)).comp (map p) =
      (incl U).comp (write b (d.all _)) := by
    apply read_injective
    rw [read_pre,read_post,read_write,read_write,sq.w]
  obtain ⟨c,f,g⟩ := h _ _ e
  exact ⟨⟨read c,(congrArg read f).trans (read_write _ _),
    (congrArg read g).trans (read_write _ _)⟩⟩

end
end WeakUnits.Geometry.Rectangular
