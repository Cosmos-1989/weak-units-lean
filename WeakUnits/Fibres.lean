module
public import Std

@[expose] public section

/-!
# Strict composition in fixed top-cell fibres

Think of a colour as a parallel pair of 3-cells. The relation P records the
boundary calculus. A filler witnesses a possible output, with no function of
chosen composites in the input. All component relations stay over one colour.
The number of directions is arbitrary, including the four used in §6.
-/

namespace WeakUnits.Fibres

universe u v
variable {B : Type u} {X : B → Type v} {directions : Nat} {P : Fin directions → B → B → B → Prop}

/-- A binary filler relates two top cells to a possible output in the prescribed fibre. -/
abbrev Fill (X : B → Type v) (P : Fin directions → B → B → B → Prop) :=
  ∀ {i a b c}, P i a b c → X a → X b → X c → Prop

/-- An operation at every allowed boundary, with no values required on unmatched inputs. -/
abbrev Ops (Y : B → Type v) (P : Fin directions → B → B → B → Prop) :=
  ∀ {i a b c}, P i a b c → Y a → Y b → Y c

/-- Associativity and interchange on every typed triple and rectangle, in execution order. -/
def Strict {Y : B → Type v} (m : Ops Y P) : Prop :=
  (∀ {i a b c d e f} (ab : P i a b d) (dc : P i d c f)
    (bc : P i b c e) (ae : P i a e f) (x : Y a) (y : Y b) (z : Y c),
    m dc (m ab x y) z = m ae x (m bc y z)) ∧
  (∀ {i j a b c d e f g h k}, i < j →
    ∀ (ab : P j a b e) (cd : P j c d f) (ef : P i e f k)
      (ac : P i a c g) (bd : P i b d h) (gh : P j g h k)
      (x : Y a) (y : Y b) (z : Y c) (w : Y d),
      m ef (m ab x y) (m cd z w) = m gh (m ac x z) (m bd y w))

/-- For each elementary pasting there is one pair of evaluations whose
outputs are connected inside the common boundary fibre. -/
def Coherence (R : ∀ b, Setoid (X b)) (F : Fill X P) : Prop :=
  (∀ {i a b c d e f} (ab : P i a b d) (dc : P i d c f)
    (bc : P i b c e) (ae : P i a e f) (x : X a) (y : X b) (z : X c),
    ∃ u v l r, F ab x y u ∧ F dc u z l ∧ F bc y z v ∧ F ae x v r ∧ (R f).r l r) ∧
  (∀ {i j a b c d e f g h k}, i < j →
    ∀ (ab : P j a b e) (cd : P j c d f) (ef : P i e f k)
      (ac : P i a c g) (bd : P i b d h) (gh : P j g h k)
      (x : X a) (y : X b) (z : X c) (w : X d),
      ∃ s t u v l r, F ab x y s ∧ F cd z w t ∧ F ef s t l ∧
        F ac x z u ∧ F bd y w v ∧ F gh u v r ∧ (R k).r l r)

/-- Every filler computes the operation on the two input components. -/
def Computes (R : ∀ b, Setoid (X b)) (F : Fill X P)
    (m : Ops (fun b => Quotient (R b)) P) : Prop :=
  ∀ {i a b c} (p : P i a b c) {x y z}, F p x y z →
    m p (Quotient.mk (R a) x) (Quotient.mk (R b) y) = Quotient.mk (R c) z

/-- Component descent criterion for the algebraic step of Lemma 6.1. -/
theorem descent (R : ∀ b, Setoid (X b)) (F : Fill X P)
    (total : ∀ {i a b c} (p : P i a b c) (x : X a) (y : X b), ∃ z, F p x y z)
    (unique : ∀ {i a b c} (p : P i a b c) {x x' y y' z z'},
      (R a).r x x' → (R b).r y y' → F p x y z → F p x' y' z' → (R c).r z z') :
    Coherence (P := P) R F ↔ ∃ m : Ops (fun b => Quotient (R b)) P,
      Computes (P := P) R F m ∧ Strict (P := P) (Y := fun b => Quotient (R b)) m ∧ ∀ n : Ops (fun b => Quotient (R b)) P, Computes (P := P) R F n → @n = @m := by
  constructor
  · intro h
    let pick {i a b c} (p : P i a b c) (x : X a) (y : X b) :=
      Classical.choose (total p x y)
    have spec {i a b c} (p : P i a b c) (x : X a) (y : X b) :
        F p x y (pick p x y) := Classical.choose_spec (total p x y)
    let m : Ops (fun b => Quotient (R b)) P := fun {_ _ _ c} p =>
      Quotient.lift₂ (fun x y => Quotient.mk (R c) (pick p x y))
        (fun _ _ _ _ hx hy => Quotient.sound (unique p hx hy (spec p _ _) (spec p _ _)))
    have calcF : Computes (P := P) R F m := by
      intro i a b c p x y z fill
      exact Quotient.sound (unique p ((R a).refl x) ((R b).refl y) (spec p x y) fill)
    refine ⟨m, calcF, ⟨?_, ?_⟩, ?_⟩
    · intro i a b c d e f ab dc bc ae x y z
      induction x using Quotient.inductionOn with | _ x =>
      induction y using Quotient.inductionOn with | _ y =>
      induction z using Quotient.inductionOn with | _ z =>
      obtain ⟨u,v,l,r,hu,hl,hv,hr,path⟩ := h.1 ab dc bc ae x y z
      rw [calcF ab hu, calcF dc hl, calcF bc hv, calcF ae hr]
      exact Quotient.sound path
    · intro i j a b c d e f g k l ij ab cd ef ac bd gh x y z w
      induction x using Quotient.inductionOn with | _ x =>
      induction y using Quotient.inductionOn with | _ y =>
      induction z using Quotient.inductionOn with | _ z =>
      induction w using Quotient.inductionOn with | _ w =>
      obtain ⟨s,t,u,v,r,q,hs,ht,hr,hu,hv,hq,path⟩ := h.2 ij ab cd ef ac bd gh x y z w
      rw [calcF ab hs, calcF cd ht, calcF ef hr, calcF ac hu, calcF bd hv, calcF gh hq]
      exact Quotient.sound path
    · intro n hn
      funext i a b c p x y
      induction x using Quotient.inductionOn with | _ x =>
      induction y using Quotient.inductionOn with | _ y =>
      exact (hn p (spec p x y)).trans (calcF p (spec p x y)).symm
  · rintro ⟨m,hm,strict,_⟩
    constructor
    · intro i a b c d e f ab dc bc ae x y z
      obtain ⟨u,hu⟩ := total ab x y
      obtain ⟨l,hl⟩ := total dc u z
      obtain ⟨v,hv⟩ := total bc y z
      obtain ⟨r,hr⟩ := total ae x v
      refine ⟨u,v,l,r,hu,hl,hv,hr,Quotient.exact ?_⟩
      rw [← hm dc hl, ← hm ab hu, ← hm ae hr, ← hm bc hv]
      exact strict.1 ab dc bc ae _ _ _
    · intro i j a b c d e f g k l ij ab cd ef ac bd gh x y z w
      obtain ⟨s,hs⟩ := total ab x y
      obtain ⟨t,ht⟩ := total cd z w
      obtain ⟨r,hr⟩ := total ef s t
      obtain ⟨u,hu⟩ := total ac x z
      obtain ⟨v,hv⟩ := total bd y w
      obtain ⟨q,hq⟩ := total gh u v
      refine ⟨s,t,u,v,r,q,hs,ht,hr,hu,hv,hq,Quotient.exact ?_⟩
      rw [← hm ef hr, ← hm ab hs, ← hm cd ht, ← hm gh hq, ← hm ac hu, ← hm bd hv]
      exact strict.2 ij ab cd ef ac bd gh _ _ _ _

end WeakUnits.Fibres
