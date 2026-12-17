module
public import WeakUnits.ThetaSupportWreath
public import WeakUnits.Site

@[expose] public section

/-!
# Eilenberg–Zilber decomposition by collapse

The argument uses three facts proved recursively for the wreath categories.
A split epimorphism lowers size unless it is an identity. Every nonidentity
endomorphism factors through a proper split epimorphism. Split epimorphisms
are determined by their sections. Thus an endomorphism stabilizing any
nondegenerate section is the identity. Applying this observation to composites
of two degeneracies and their sections gives uniqueness for every presheaf.
-/
namespace WeakUnits.Theta
open Site

def Split {C : Cat} {x y} (p : C.hom x y) : Prop :=
  ∃ s, C.mul s p = C.unit y

structure Collapse (C : Cat) (S : Support C) : Prop where
  connected : ∀ x y, Nonempty (C.hom x y)
  lower : ∀ {x y} {f : C.hom x y}, Split f → S.size y ≤ S.size x
  rigid : ∀ {x y} {f : C.hom x y}, Split f → S.size y = S.size x → x = y ∧ HEq f (C.unit x)
  drop : ∀ {x} (f : C.hom x x), f ≠ C.unit x →
    ∃ (y : C.Obj) (p : C.hom x y) (q : C.hom y x), Split p ∧ S.size y < S.size x ∧ C.mul p q = f
  sections : ∀ {x y} {f g : C.hom x y}, Split f → Split g →
    (∀ s, C.mul s f = C.unit y ↔ C.mul s g = C.unit y) → f = g

namespace Collapse
variable {C : Cat} {S : Support C} (H : Collapse C S) {x y z : C.Obj} {X : SetPre C}

theorem compose {p : C.hom x y} {q : C.hom y z} (a : Split p) (b : Split q) :
    Split (C.mul p q) := by
  obtain ⟨s,hs⟩ := a
  obtain ⟨t,ht⟩ := b
  refine ⟨C.mul t s,?_⟩
  rw [C.assoc,← C.assoc s,hs,C.left,ht]

/-- A section is nondegenerate if it is not pulled back by a proper collapse. -/
def Nondegenerate (S : Support C) (X : SetPre C) {x : C.Obj} (a : X.obj x) : Prop :=
  ∀ {y} (p : C.hom x y), Split p → ∀ b, X.res p b = a → S.size x ≤ S.size y

include H in
theorem stabilizer {a : X.obj x} (h : Nondegenerate S X a)
    {f : C.hom x x} (e : X.res f a = a) : f = C.unit x := by
  apply Classical.byContradiction
  intro k
  obtain ⟨y,p,q,hp,lt,rfl⟩ := H.drop f k
  exact Nat.not_lt_of_ge (h p hp _ ((X.comp p q a).trans e)) lt

theorem decompose (a : X.obj x) :
    ∃ (y : C.Obj) (p : C.hom x y) (b : X.obj y), Split p ∧ Nondegenerate S X b ∧ X.res p b = a := by
  induction n : S.size x using Nat.strongRecOn generalizing x with
  | ind n ih =>
    by_cases u : Nondegenerate S X a
    · exact ⟨x,C.unit x,a,⟨C.unit x,C.left _⟩,u,X.ident a⟩
    unfold Nondegenerate at u
    simp only [Classical.not_forall] at u
    obtain ⟨y,p,hp,b,rfl,k⟩ := u
    obtain ⟨z,q,c,hq,hc,rfl⟩ := ih (S.size y) (by omega) b rfl
    exact ⟨z,C.mul p q,c,compose hp hq,hc,(X.comp _ _ _).symm⟩

include H in
theorem unique {p : C.hom x y} {q : C.hom x z} {a : X.obj y} {b : X.obj z}
    (hp : Split p) (hq : Split q) (ha : Nondegenerate S X a) (hb : Nondegenerate S X b)
    (e : X.res p a = X.res q b) : y = z ∧ HEq p q ∧ HEq a b := by
  have one (s : C.hom y x) (t : C.hom z x) (hs : C.mul s p = C.unit y)
      (ht : C.mul t q = C.unit z) : C.mul (C.mul s q) (C.mul t p) = C.unit y := by
    apply H.stabilizer ha
    rw [← X.comp,← X.comp t,e,X.comp t q,ht,X.ident,← X.comp,← e,X.comp s p,hs,X.ident]
  have two (s : C.hom y x) (t : C.hom z x) (hs : C.mul s p = C.unit y)
      (ht : C.mul t q = C.unit z) : C.mul (C.mul t p) (C.mul s q) = C.unit z := by
    apply H.stabilizer hb
    rw [← X.comp,← X.comp s,← e,X.comp s p,hs,X.ident,← X.comp,e,X.comp t q,ht,X.ident]
  obtain ⟨s,hs⟩ := hp
  obtain ⟨t,ht⟩ := hq
  have h : Split (C.mul s q) := ⟨_,two s t hs ht⟩
  have k : Split (C.mul t p) := ⟨_,one s t hs ht⟩
  have eq := Nat.le_antisymm (H.lower h) (H.lower k)
  obtain rfl := (H.rigid h eq).1
  have same : p = q := by
    apply H.sections ⟨s,hs⟩ ⟨t,ht⟩
    intro r
    exact ⟨fun hr => eq_of_heq (H.rigid ⟨_,two r t hr ht⟩ rfl).2,
      fun hr => eq_of_heq (H.rigid ⟨_,one s r hs hr⟩ rfl).2⟩
  subst q
  have u := congrArg (X.res s) e
  rw [X.comp,X.comp,hs,X.ident,X.ident] at u
  exact ⟨rfl,HEq.rfl,heq_of_eq u⟩

end Collapse
end WeakUnits.Theta
