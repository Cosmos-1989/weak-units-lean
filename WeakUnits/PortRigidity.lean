module
public import WeakUnits.PortSuccessor

@[expose] public section

/-! # Rigidity of labelled port diagrams, including repeated letters -/
namespace WeakUnits.Rewriting
namespace Connections
variable {P : Rules} {E : Type} {x y : Word P} {l : History P} {p : List E}
  {i j k : Nat} {e a b : E} {s : Step P}
theorem Follow.valid (r : Run x l y) (f : Follow p l i (some a) j) : i < x.length := by
  generalize e : some a = u at f
  induction f generalizing x with
  | boundary => cases e
  | enter h =>
    cases r with
    | cons t _ =>
      subst x
      obtain ⟨rfl,u⟩ := h
      simp only [Step.src,List.length_append]
      omega
  | pass h _ ih =>
    cases r with
    | cons t b =>
      subst x
      have v := ih b e
      simp only [Step.dst,List.length_append] at v
      simp only [Step.src,List.length_append]
      rcases h with ⟨_,_⟩|⟨_,_,_⟩ <;> omega

theorem output_preimage (s : Step P) (i : Nat) :
    (∃ j, j < (P.output s.rule).length ∧ i = s.left.length + j) ∨
    ∃ k, s.bypass k i := by
  by_cases e : i < s.left.length
  · exact .inr ⟨i,.inl ⟨e,rfl⟩⟩
  by_cases v : i < s.left.length + (P.output s.rule).length
  · exact .inl ⟨i - s.left.length,by omega,by omega⟩
  exact .inr ⟨_,.inr ⟨i - (s.left.length + (P.output s.rule).length),rfl,by omega⟩⟩

/-- All boxes are reached by propagating determinacy from the ordered
inputs. Each step consumes at least one wire. -/
theorem propagate (r : Run x l y) (f : p.length = l.length) (T : E → Prop)
    (first : ∀ a i j, Follow p l i (some a) j → T a)
    (next : ∀ a b i j, Leads p l a i (some b) j → T a → T b) :
    ∀ a ∈ p, T a := by
  induction r generalizing p with
  | nil =>
    have z : p = [] := List.length_eq_zero_iff.mp f
    simp [z]
  | @cons x y s l h r ih =>
    cases p with
    | nil => cases f
    | cons a p =>
      have t : T a := first a s.left.length 0 (.enter ⟨rfl,List.length_pos_iff.mpr (P.positive _)⟩)
      have g : ∀ b i j, Follow p l i (some b) j → T b := by
        intro b i j e
        rcases output_preimage s i with ⟨k,u,rfl⟩ | ⟨k,u⟩
        · exact next a b k j (.here u e) t
        exact first b k j (.pass u e)
      intro b v
      rcases List.mem_cons.mp v with rfl|w
      · exact t
      exact ih (Nat.succ.inj f) g (fun c d i j e => next c d i j (.later e)) b w

/-- Fixing the external input order and preserving the output port
of each feeding box suffices. Neither bijectivity of the box map nor
preservation of the other labels is needed. -/
theorem rigid (D : Board P) (σ : D.Event → D.Event)
    (first : ∀ a i j, Follow D.order D.steps i (some a) j →
      Follow D.order D.steps i (some (σ a)) j)
    (next : ∀ a b i j, Leads D.order D.steps a i (some b) j →
      Leads D.order D.steps (σ a) i (some (σ b)) j) :
    σ = id := by
  funext a
  apply propagate D.plot.run D.plot.length (fun b => σ b = b) _ _ a (D.finite a)
  · intro b i j e
    exact Option.some.inj ((first b i j e).unique e).1
  intro b c i j e t
  have h := next b c i j e
  rw [t] at h
  exact Option.some.inj (Leads.unique D.nodup h e).1

end Connections
end WeakUnits.Rewriting
