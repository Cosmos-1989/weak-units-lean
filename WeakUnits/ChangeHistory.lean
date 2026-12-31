module
public import WeakUnits.OrbitCutTransport

@[expose] public section

/-! # Theorem 3.2 with explicit change of initial word and transport of all cuts -/
namespace WeakUnits.Rewriting.Syntax
open Words Orders Marked Cutting
variable {P : Rules} {Z : Three P} {I : Type}
variable {l k m : Steps3 Z}
theorem change_history {l k : List (Action Z)} (h : orbit l k) :
    ∃ f : Fin l.length → Fin k.length, Carries l k f ∧
      (∀ g, Carries l k g → g = f) ∧
      (∃ g, Carries k l g ∧ (∀ i, g (f i) = i) ∧ ∀ j, f (g j) = j) ∧
      (∀ i j, earlier k (f i) (f j) ↔ earlier l i j) ∧
      (∀ w m, tracks l w m ↔ tracks k (w.map f) m) ∧
      (∀ p D, reads (tracks k) p D ↔ reads (tracks l) p (D.map (fun v => v ∘ f))) ∧
      ∀ m g u, Carries k m g → Carries l m u → g ∘ f = u := by
  obtain ⟨f,t,s⟩ := unique_names h
  refine ⟨f,t,s,t.reverse,t.order h,t.all_tracks,fun _ _ => t.reads_iff h,?_⟩
  intro m g u a b
  have r : tracks l (List.finRange l.length) l :=
    tracks_iff.mpr ⟨number l,.refl _,plain_number _,labels_number _⟩
  have e := (t.comp a) _ _ r
  have d := b _ _ r
  rw [tracks_eq] at e d
  exact funext fun i => List.map_inj_left.mp ((orbitEvents m).named e d) i (List.mem_finRange _)

end WeakUnits.Rewriting.Syntax
