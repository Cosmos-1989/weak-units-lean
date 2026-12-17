module
public import WeakUnits.Fibres

@[expose] public section

/-!
# Boundary calculus and selection in dimension four

A lower skeleton enters only through its three-arrows, the lower faces
needed to test matching, and composition in the three lower directions.
Products on nonmatching inputs to `join` are immaterial. No such defaults
are needed for four-cells, whose fibres may be empty.
-/
namespace WeakUnits.Globular
open WeakUnits.Fibres
universe u v

/-- The part of a three-skeleton used in forming boundaries. Two
three-arrows are parallel exactly when they have the same lower faces. -/
structure Skeleton (A : Type u) where
  face : Fin 3 → Type u
  src : (i : Fin 3) → A → face i
  tgt : (i : Fin 3) → A → face i
  join : Fin 3 → A → A → A
  congr : ∀ i a b c d, tgt i a = src i c →
    (∀ j, src j a = src j b ∧ tgt j a = tgt j b) →
    (∀ j, src j c = src j d ∧ tgt j c = tgt j d) →
    ∀ j, src j (join i a c) = src j (join i b d) ∧ tgt j (join i a c) = tgt j (join i b d)

variable {A : Type u} (S : Skeleton A)

/-- A four-cell boundary is an actual parallel pair of three-arrows. -/
structure Pair where
  fst : A
  snd : A
  parallel : ∀ j, S.src j fst = S.src j snd ∧ S.tgt j fst = S.tgt j snd

variable {S}

/-- Lower directions match on lower faces. In direction 3 the middle
three-arrow must agree literally. -/
def Match (i : Fin 4) (a b : Pair S) : Prop :=
  if h : i.val < 3 then S.tgt ⟨i.val,h⟩ a.fst = S.src ⟨i.val,h⟩ b.fst else a.snd = b.fst

/-- For lower products compose corresponding faces. For the top product keep the exterior faces. -/
def output {i : Fin 4} {a b : Pair S} (h : Match i a b) : Pair S := by
  unfold Match at h
  split at h
  next hi =>
    let j : Fin 3 := ⟨i.val, hi⟩
    exact ⟨S.join j a.fst b.fst, S.join j a.snd b.snd,
      S.congr j _ _ _ _ h a.parallel b.parallel⟩
  next =>
    exact ⟨a.fst,b.snd,fun j =>
      ⟨(a.parallel j).1.trans ((congrArg (S.src j) h).trans (b.parallel j).1),
       (a.parallel j).2.trans ((congrArg (S.tgt j) h).trans (b.parallel j).2)⟩⟩

/-- The graph of boundary composition. -/
def Shape (S : Skeleton A) (i : Fin 4) (a b c : Pair S) : Prop :=
  ∃ h : Match i a b, output h = c

/-- Keep both faces of a boundary, with no condition on its top-cell labels. -/
def Keep (sel : A → Prop) (a : Pair S) : Prop := sel a.fst ∧ sel a.snd

theorem closed {sel : A → Prop}
    (sub : ∀ i a b, S.tgt i a = S.src i b → sel a → sel b → sel (S.join i a b))
    {i} {a b : Pair S} (ha : Keep sel a) (hb : Keep sel b) (h : Match i a b) :
    Keep sel (output h) := by
  unfold output
  split
  next hi =>
    let j : Fin 3 := ⟨i.val,hi⟩
    have h₁ : S.tgt j a.fst = S.src j b.fst := by
      unfold Match at h
      rw [dite_eq_left hi] at h
      exact h
    have h₂ := (a.parallel j).2.symm.trans (h₁.trans (b.parallel j).1)
    exact ⟨sub j _ _ h₁ ha.1 hb.1, sub j _ _ h₂ ha.2 hb.2⟩
  next => exact ⟨ha.1,hb.2⟩

variable {X : Pair S → Type v} {sel : A → Prop}

/-- Boundary composition on the selected three-skeleton. -/
def Restricted (S : Skeleton A) (sel : A → Prop) (i : Fin 4)
    (a b c : {a : Pair S // Keep sel a}) : Prop :=
  Shape S i a.val b.val c.val

/-- Whenever two selected boundaries match there is exactly one selected output. -/
theorem selected_boundary
    (sub : ∀ i a b, S.tgt i a = S.src i b → sel a → sel b → sel (S.join i a b))
    {i} {a b : {a : Pair S // Keep sel a}} (h : Match i a.val b.val) :
    ∃ c, Restricted S sel i a b c ∧ ∀ d, Restricted S sel i a b d → d = c := by
  refine ⟨⟨output h,closed sub a.property b.property h⟩, ⟨h,rfl⟩, ?_⟩
  rintro d ⟨hd,eq⟩
  exact Subtype.ext eq.symm

/-- Strict products of components restrict to every composition-closed
selection of the three-skeleton. The same operation computes every filler. -/
theorem selected_products (R : ∀ b, Setoid (X b)) (F : Fill X (Shape S))
    (total : ∀ {i a b c} (p : Shape S i a b c) (x : X a) (y : X b), ∃ z, F p x y z)
    (uniq : ∀ {i a b c} (p : Shape S i a b c) {x x' y y' z z'},
      (R a).r x x' → (R b).r y y' → F p x y z → F p x' y' z' → (R c).r z z')
    (coh : Coherence (P := Shape S) R F)
    (sub : ∀ i a b, S.tgt i a = S.src i b → sel a → sel b → sel (S.join i a b)) :
    ∃ m : Ops (fun a => Quotient (R a.val)) (Restricted S sel),
      Strict (Y := fun a => Quotient (R a.val)) (P := Restricted S sel) m ∧
      ∀ i (a b : {a : Pair S // Keep sel a}) (_ : Match i a.val b.val),
      ∃ c, ∃ p : Restricted S sel i a b c, (∀ d, Restricted S sel i a b d → d = c) ∧
        ∀ x y z, F p x y z →
          m p (Quotient.mk (R a.val) x) (Quotient.mk (R b.val) y) = Quotient.mk (R c.val) z := by
  obtain ⟨n,calcF,strict,_⟩ := (descent (P := Shape S) R F total uniq).mp coh
  let m : Ops (fun a => Quotient (R a.val)) (Restricted S sel) :=
    fun {i a b c} p => @n i a.val b.val c.val p
  refine ⟨m, ⟨?_,?_⟩, ?_⟩
  · intro i a b c d e f
    exact @strict.1 i a.val b.val c.val d.val e.val f.val
  · intro i j a b c d e f g h k
    exact @strict.2 i j a.val b.val c.val d.val e.val f.val g.val h.val k.val
  · intro i a b h
    obtain ⟨c,p,unique⟩ := selected_boundary (S := S) (a := a) (b := b) sub h
    exact ⟨c,p,unique,fun _ _ _ fill => calcF p fill⟩

end WeakUnits.Globular
