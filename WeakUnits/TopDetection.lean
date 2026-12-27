module
public import WeakUnits.TopReflector

@[expose] public section

/-! # Testing equivalences against all complete truncated Θ-models -/

namespace WeakUnits.Theta.Positive.Models
open Site Entire SmallObject
open Pasting (Simp Map KanFibration TrivialFibration Truncated HEquiv)
open Outer (CompleteSegal)
open Realization (Pointwise)
open Rect.Multi (Top truncated)
noncomputable section
variable {n : Nat} {X Y Z T : Pre (theta n)}

variable {a : Transform X Y}

theorem of_pointwise (h : Pointwise a) : Local a :=
  fun _ k => Entire.into_equiv h k.1.fibrant.injective

theorem Local.inverse (h : Local a) (k : Model X) (l : Model Y) :
    ∃ b : Transform Y X, (X.maps X).cls (a.thenMap b).plain =
      (X.maps X).cls (Transform.id X).plain ∧ (Y.maps Y).cls (b.thenMap a).plain =
      (Y.maps Y).cls (Transform.id Y).plain := by
  obtain ⟨s,e⟩ := (h X k).onto (Transform.id X).plain
  rw [← Transform.plain_forget s] at e
  exact ⟨Transform.forget s,e,(h _ l).one (congrArg (a.out X).components e)⟩

theorem local_iff (k : Model X) (l : Model Y) :
    Local a ↔ Pointwise a := by
  refine ⟨fun h => ?_,of_pointwise⟩
  obtain ⟨b,s,t⟩ := h.inverse k l
  exact fun x => ⟨b.val x,Realization.at_shape s x,Realization.at_shape t x⟩

theorem detects (a : Transform X Y) : Local a ↔ Pointwise (map a) :=
  (preserves_iff _).symm.trans (local_iff (model _) (model _))

theorem on_model (k : Model X) : Pointwise (unit X) :=
  (local_iff k (model X)).mp (unit_local X)

theorem idempotent (X : Pre (theta n)) : Pointwise (unit (obj X)) :=
  on_model (model X)

theorem action (X : Pre (theta n)) : Pointwise (map (unit X)) :=
  (detects _).mp (unit_local X)

/-- Compare the two maps into the double replacement in the simplicial
mapping space, without choosing an algebra structure on the target. -/
theorem coherent (X : Pre (theta n)) :
    ((obj X).maps (obj (obj X))).cls (map (unit X)).plain =
      ((obj X).maps (obj (obj X))).cls (unit (obj X)).plain :=
  (unit_local X _ (model (obj X))).one
    (congrArg (fun a => (X.maps _).cls (Transform.plain a)) (natural (unit X)))

end
end WeakUnits.Theta.Positive.Models
