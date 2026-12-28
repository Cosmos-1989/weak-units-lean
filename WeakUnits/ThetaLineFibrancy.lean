module
public import WeakUnits.ThetaLineCylinders
public import WeakUnits.ThetaLineReplacement

@[expose] public section

/-! # Cylinder fibrancy and injective fibrancy agree under the change of index -/

namespace WeakUnits.Rezk.Kan.Basis
open Tamsamani Transfer Coordinates
open Pasting (Arrow Simp Map HEquiv KanObject TrivialFibration PartialMap Sub Below)
open Enriched (asSpace)
open Classical
noncomputable section

namespace Line
open Theta (theta Pre Transform horizontal includeArrow InjectiveFibrant)
variable {m n k l : Nat} {L K M : Simp} {A B X Y : Space.{0} 1}
  {R S T : Pre (theta 1)}

theorem readable (h : InjectiveFibrant S) : Fibrant (read S) := by
  rintro _ ⟨B,U,i,rfl⟩ a b _
  have m : ∀ x n, Function.Injective (@Map.app _ _ ((indexed (incl (tube U i))).val x) n) :=
    fun _ _ _ _ e => Subtype.ext e
  have e (x : (theta 1).Obj) : HEquiv ((indexed (incl (tube U i))).val x) :=
    map_equiv (Rows.inverse (tubeEquiv U i) x.len)
  obtain ⟨g,l⟩ := h _ m (fun x => (e x).vertical (m x)) (decode a)
  exact ⟨encode g,congrArg encode l,Hom.ext fun _ => rfl⟩

theorem fibrant_iff (X : Space.{0} 1) :
    Fibrant X ↔ InjectiveFibrant (present X) := by
  refine ⟨injective,fun k => ?_⟩
  let u := encode (Transform.id (present X))
  rintro _ ⟨B,U,i,rfl⟩ a b _
  obtain ⟨g,l⟩ := (readable k).tube U i (a.comp u)
  exact ⟨forget g,congrArg (fun v => Hom.comp v (identify X)) l,Hom.ext fun _ => rfl⟩

theorem unindex {f : Transform S T} (i : ∀ x n, Function.Injective (@Map.app _ _ (f.val x) n)) :
    Mono (readMap f) := fun p k => i (line p.1) k

theorem indexed_mono {i : Hom A B} (h : Mono i) :
    ∀ x n, Function.Injective (@Map.app _ _ ((indexed i).val x) n) :=
  fun x k => h (x.len,()) k

end Line

end
end WeakUnits.Rezk.Kan.Basis
