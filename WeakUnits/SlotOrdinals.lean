module
public import WeakUnits.FullCuts
public import WeakUnits.ThetaSupportWreath

@[expose] public section

/-! # The unique active ordinal map over a refinement of top strings -/
namespace WeakUnits.Cutting.Scale
open Join Join.Levels Orders Pasting Theta.Support
variable {E : Type} {R : E → E → Prop} {P Q S : E → Prop}
  {F : Levels R P} {G : Levels R Q} {H : Levels R S} {m n k : Nat}

def Tracks (A : Scale F m) (B : Scale G n) (f : Arrow m n) :=
  ∀ i hi, B.cut _ (f.bound i hi) = mask Q (A.cut i hi)

theorem mask_mono {p q : E → Bool} (h : Included p q) : Included (mask Q p) (mask Q q) :=
  fun x e => mark.mpr ((mark.mp e).imp_right (h x))

theorem mask_eq {p q : E → Bool} (h : ∀ x, q x = true → Q x)
    (e : ∀ x, Q x → p x = q x) : q = mask Q p := by
  funext x
  apply Bool.eq_iff_iff.mpr
  rw [mark]
  exact ⟨fun t => ⟨h x t,(e x (h x t)).trans t⟩,fun ⟨v,w⟩ => (e x v).symm.trans w⟩

variable {A : Scale F m} {B : Scale G n} {C : Scale H k}
    {f g : Arrow m n} {d : Arrow n k}

theorem Tracks.unique (h : Tracks A B f) (t : Tracks A B g) : f = g :=
  Arrow.ext fun i hi => B.inj ((h i hi).trans (t i hi).symm)

theorem Tracks.identity (A : Scale F m) : Tracks A A (Arrow.ident m) :=
  fun i hi => mask_eq (A.bound i hi) (fun _ _ => rfl)

theorem Tracks.comp (incl : ∀ x, S x → Q x) (h : Tracks A B f) (t : Tracks B C d) :
    Tracks A C (f.comp d) := by
  intro i hi
  change C.cut _ (d.bound _ (f.bound i hi)) = _
  rw [t,h]
  funext x
  apply Bool.eq_iff_iff.mpr
  rw [mark,mark,mark]
  exact ⟨fun ⟨e,_,w⟩ => ⟨e,w⟩,fun ⟨e,w⟩ => ⟨e,incl x e,w⟩⟩

theorem Tracks.active (incl : ∀ x, Q x → P x) (h : Tracks A B f) : Ordinal.Active f := by
  constructor
  · apply B.inj (hi := f.bound 0 (Nat.zero_le _)) (hj := Nat.zero_le _)
    rw [h,A.first,B.first]
    exact (mask_eq (fun _ e => False.elim (Bool.false_ne_true e)) (fun _ _ => rfl)).symm
  apply B.inj (hi := f.bound m (Nat.le_refl _)) (hj := Nat.le_refl _)
  rw [h,A.last,B.last]
  exact (mask_eq (fun _ => total_iff.mp) (fun x v =>
    (total_iff.mpr (incl x v)).trans (total_iff.mpr v).symm)).symm

theorem Tracks.restrict (incl : ∀ x, Q x → P x) (h : Tracks A B f) :
    ∀ p, (crop incl F).has p → G.has p := by
  rintro _ ⟨a,p,t,rfl⟩
  obtain ⟨i,u,_,rfl⟩ := (A.inner _).mp t
  rw [← h] at a ⊢
  exact B.internal _ _ a

theorem crop_vertex (A : Scale F m) (B : Scale G n) (incl : ∀ x, Q x → P x)
    (h : ∀ p, (crop incl F).has p → G.has p) (i : Nat) (hi : i ≤ m) :
    ∃ j : Fin (n+1), B.cut _ (Nat.le_of_lt_succ j.isLt) = mask Q (A.cut i hi) := by
  suffices ∃ j, ∃ hj : j ≤ n, B.cut j hj = mask Q (A.cut i hi) by
    obtain ⟨j,hj,r⟩ := this
    exact ⟨⟨j,Nat.lt_succ_of_le hj⟩,r⟩
  rw [B.occurs]
  by_cases t : ∃ x, Q x ∧ A.cut i hi x = true
  · by_cases u : ∃ y, Q y ∧ A.cut i hi y = false
    · obtain ⟨x,a,b⟩ := t
      obtain ⟨y,c,e⟩ := u
      have v : mask Q (A.cut i hi) y = false :=
        Bool.eq_false_iff.mpr fun w => Bool.false_ne_true (e.symm.trans (mark.mp w).2)
      exact .inr (.inr (h _ ⟨⟨⟨x,a,mark.mpr ⟨a,b⟩⟩,⟨y,c,v⟩⟩,_,A.internal i hi
        ⟨⟨x,incl x a,b⟩,⟨y,incl y c,e⟩⟩,rfl⟩))
    refine .inr (.inl (mask_eq (fun _ => total_iff.mp) ?_).symm)
    intro y e
    cases b : A.cut i hi y with
    | false => exact False.elim (u ⟨y,e,b⟩)
    | true => exact (total_iff.mpr e).symm
  apply Or.inl
  funext x
  exact Bool.eq_false_iff.mpr (fun v => t ⟨x,mark.mp v⟩)

theorem ordinal (A : Scale F m) (B : Scale G n) (incl : ∀ x, Q x → P x) :
    (∀ p, (crop incl F).has p → G.has p) ↔
      ∃ f, Ordinal.Active f ∧ Tracks A B f ∧ ∀ g, Tracks A B g → g = f := by
  constructor
  · intro h
    let j := fun i hi => (crop_vertex A B incl h i hi).choose
    have e : ∀ i hi, B.cut (j i hi).val (Nat.le_of_lt_succ (j i hi).isLt) =
        mask Q (A.cut i hi) := fun i hi => (crop_vertex A B incl h i hi).choose_spec
    let f : Arrow m n := {
      atV i hi := (j i hi).val
      bound i hi := Nat.le_of_lt_succ (j i hi).isLt
      mono := by
        intro i l hi hl t
        apply (B.order _ _ (Nat.le_of_lt_succ (j i hi).isLt)
          (Nat.le_of_lt_succ (j l hl).isLt)).mp
        rw [e,e]
        exact mask_mono ((A.order i l hi hl).mpr t) }
    have r : Tracks A B f := e
    exact ⟨f,r.active incl,r,fun _ w => w.unique r⟩
  rintro ⟨_,_,w,_⟩
  exact w.restrict incl

end WeakUnits.Cutting.Scale
