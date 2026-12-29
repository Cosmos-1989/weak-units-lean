module
public import WeakUnits.LocalizedAssignments

@[expose] public section

/-! # The simultaneous prescription criterion on a completed relative nerve -/
namespace WeakUnits.Rezk.Kan.MG
open Tamsamani Transfer
open Ordinary (Relative RelFun)
noncomputable section
variable {C D : Relative.{1,0}} {X Y : Space.{1} 1} {m n k : Nat}
namespace Edges

open Vertices (Transport)
variable {F : RelFun C D} {h : Ids C} {l : Ids D} {d : WeakLaws D}
  {s : C.Obj → D.Obj} {w : ∀ a, D.Hom (F.obj a) (s a)} {e : ∀ a, D.weak (w a)}
  (T : Transport F h l d s w e)

variable (M : Assignment C D s)

theorem realize (a : Admissible T M) :
    ∃ T' : Transport F h l d s w e, Prescribes T' M := by
  obtain ⟨E⟩ := extend (CSS.isComplete D).fibrant (localize h) T.sent
    (s := objectOf l ∘ s) T.on_objects (Vertices.localized_mono h) (admissible T M a)
  obtain ⟨u,b,c,r⟩ := E.adjust T.H rfl
  let T' : Transport F h l d s w e := ⟨u,b.trans T.initial,r.trans T.tracks⟩
  have p : T'.sent = E.sent := c
  refine ⟨T',?_⟩
  intro x y f
  apply Subtype.ext
  change T'.sent.app (p := edge) (k := 0)
    ((localize h).app (p := edge) (k := 0) (segment (A := C) f)) = _
  rw [p]
  exact E.on_arrow f

theorem criterion :
    (∃ T' : Transport F h l d s w e, Prescribes T' M) ↔ Admissible T M := by
  refine ⟨?_,realize T M⟩
  rintro ⟨T',p⟩ a b f
  rw [← p f]
  exact congrFun ((T.action_independent T' a b).classes ())
    (cls (n := 0) (maps h a b) (p := ()) (localized h f))

theorem coherent (r : Equivalence F) (a : Admissible T M) :
    ∃ T' : Transport F h l d s w e, Prescribes T' M ∧ Invertible T'.sent ∧ DK T'.sent ∧
    (∀ x, T'.sent.app (objectOf h x) = objectOf l (s x)) ∧
    ∀ {n : Nat} (x : Fin (n+1) → C.Obj), Invertible (T'.strings x) ∧
      Homotopic (T'.strings x) (T.strings x) := by
  obtain ⟨T',p⟩ := realize T M a
  exact ⟨T',p,T'.invertible r,T'.dk r,T'.on_objects,
    fun x => ⟨T'.tuple_test r x,T'.independent T x⟩⟩

end Edges
end
end WeakUnits.Rezk.Kan.MG
