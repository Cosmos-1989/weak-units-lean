module
public import WeakUnits.PortReadings
public import WeakUnits.Substitution

@[expose] public section

/-! # Rigidity and the exact classification by the port graph -/
namespace WeakUnits.Rewriting
open Line Orders
namespace Connections
variable {P : Rules} (D : Board P)
    {q r : List D.Event} {l m : History P}
structure Classification : Prop where
  order : (∀ a, ¬ Relation.TransGen (Feeds D.order D.steps) a a) ∧
    ∀ a b c, Relation.TransGen (Feeds D.order D.steps) a b →
      Relation.TransGen (Feeds D.order D.steps) b c → Relation.TransGen (Feeds D.order D.steps) a c
  equality : ∀ v : Path P, D.state = Cell.ofPath v ↔
    D.path.src = v.src ∧ Exchange D.steps v.steps
  histories : ∀ l, Exchange D.steps l ↔
    ∃ q, Reading D q l ∧ ∀ r, Reading D r l → r = q
  extensions : ∀ q, Linear D q ↔
    ∃ l, Reading D q l ∧ ∀ m, Reading D q m → m = l
  rigidity : ∀ σ : D.Event → D.Event,
    (∀ a i j, Follow D.order D.steps i (some a) j →
      Follow D.order D.steps i (some (σ a)) j) →
    (∀ a b i j, Leads D.order D.steps a i (some b) j →
      Leads D.order D.steps (σ a) i (some (σ b)) j) → σ = id

theorem classify : Classification D := by
  refine ⟨?_,fun _ => Cell.eq,?_,?_,rigid D⟩
  · rw [← flow_eq D.plot]
    exact flow_order D.tile D.nodup
  · intro l
    rw [read_iff D]
    exact ⟨fun ⟨_,h⟩ => ⟨_,h,fun _ t => t.schedule h⟩,fun ⟨_,h,_⟩ => ⟨_,h⟩⟩
  intro q
  constructor
  · intro h
    obtain ⟨l,k,_⟩ := h.realize
    exact ⟨l,k,fun _ t => t.unique k⟩
  rintro ⟨l,h,_⟩
  exact h.linear

/-- Lemma 2.1 with an arbitrary starting history. Incidences retain
the full port numbers and both boundaries, with repeated labels allowed. -/
theorem lemma_2_1 (v : Path P) :
    ∃ D : Board P, D.path = v ∧ Classification D := by
  obtain ⟨C,e,f⟩ := coordinates_boundary v.runs
  let T : Board P := ⟨_,C.tile,C.input,C.output,List.finRange _,v.steps,
    List.nodup_finRange _,List.mem_finRange,C.plotted⟩
  exact ⟨T,Path.ext e f rfl,classify T⟩

end Connections
end WeakUnits.Rewriting
