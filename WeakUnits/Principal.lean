module
public import WeakUnits.GradedPasting
public import WeakUnits.ThetaTop

@[expose] public section

/-!
# Principal arrows and the weight of a restriction

Only proper inert subshapes of nondegenerate sections need a weight
estimate. Split epimorphisms are active and precomposition can only
reduce the support. We use these facts even for degenerate sections.
-/
namespace WeakUnits.Theta
open Site
open Collapse (Nondegenerate)
variable {C : Cat} {S : Support C} {X : SetPre C} {A : Part X} {R : Type}

/-- The map to arrows concerns the complement. Its values on A can be
arbitrary, and a label need not be realized. -/
structure Principal (S : Support C) (A : Part X) (R : Type) where
  arrow : ∀ {x}, X.obj x → R
  wt : R → Weight
  total : ∀ {x y} (f : C.hom x y) (s : X.obj y), ¬ A.has s → S.active f →
    ¬ A.has (X.res f s) ∧ arrow (X.res f s) = arrow s
  proper : ∀ {x y} (e : C.hom x y) (s : X.obj y), ¬ A.has s → Nondegenerate S X s →
    S.inert e → S.size x < S.size y → ¬ A.has (X.res e s) →
      (wt (arrow (X.res e s))).lt (wt (arrow s))

namespace Principal
variable (P : Principal S A R)

theorem drop {x y} (f : C.hom x y) (s : X.obj y) (out : ¬ A.has s)
    (nd : Nondegenerate S X s) (na : ¬ S.active f) (h : ¬ A.has (X.res f s)) :
    (P.wt (P.arrow (X.res f s))).lt (P.wt (P.arrow s)) := by
  obtain ⟨z,a,b,ha,hb,rfl⟩ := S.factor f
  have l : S.size z < S.size y := by
    have ne : S.size z ≠ S.size y := fun e => na ((S.active_iff _).2
      ((congrArg S.size (S.image_factor ha hb).1).trans e))
    exact Nat.lt_of_le_of_ne (S.le hb) ne
  have r : ¬ A.has (X.res b s) := fun p => h ((X.comp a b s) ▸ A.stable a p)
  rw [← X.comp,(P.total _ _ r ha).2]
  exact P.proper b s out nd hb l r

def grading : Grading A R where
  arrow := P.arrow
  wt := P.wt
  lower := by
    intro x y f s out h
    obtain ⟨w,p,b,hp,hb,rfl⟩ := Collapse.decompose (S := S) (X := X) s
    have fresh : ¬ A.has b := fun v => out (A.stable p v)
    rw [X.comp] at h ⊢
    rw [(P.total _ _ fresh (Collapse.active_of_split S hp)).2]
    by_cases u : S.active (C.mul f p)
    · exact .inl (P.total _ _ fresh u).2
    exact .inr (P.drop _ _ fresh hb u h)

def over (r : R) {x} (s : X.obj x) := ¬ A.has s ∧ P.arrow s = r

theorem fresh {r : R} {x} (t : (P.grading.single r).obj x) :
    ¬ (P.grading.old r).has t ↔ P.over r t.val := by
  constructor
  · intro h
    exact ⟨fun e => h (.inl e),P.grading.arrow_eq r t h⟩
  · rintro ⟨out,eq⟩ (p|l)
    · exact out p
    change (P.wt (P.arrow t.val)).lt (P.wt r) at l
    rw [eq] at l
    exact Weight.irreflexive l

def lift {r : R} {x} (s : X.obj x) (e : P.over r s) : (P.grading.single r).obj x :=
  ⟨s,.inr e.2⟩

theorem nd {r : R} {x} (s : (P.grading.single r).obj x) :
    Nondegenerate S (P.grading.single r) s ↔ Nondegenerate S X s.val := by
  constructor
  · intro h y p hp b e
    obtain ⟨q,v⟩ := hp
    have hb : X.res q s.val = b := by rw [← e,X.comp,v,X.ident]
    have k := (P.grading.piece r).stable q s.property
    rw [hb] at k
    exact h p ⟨q,v⟩ ⟨b,k⟩ (Subtype.ext e)
  · intro h y p hp b e
    exact h p hp b.val (congrArg Subtype.val e)

theorem boundary {r : R} {y} (s : X.obj y) (out : P.over r s) (nd : Nondegenerate S X s)
    {x} (f : C.hom x y) :
    (P.grading.old r).has ((P.grading.single r).res f (P.lift s out)) ↔ ¬ S.active f := by
  constructor
  · intro h a
    have t := P.total f s out.1 a
    exact (P.fresh _).2 ⟨t.1,t.2.trans out.2⟩ h
  · intro na
    by_cases h : A.has (X.res f s)
    · exact .inl h
    right
    change (P.wt (P.arrow (X.res f s))).lt (P.wt r)
    rw [← out.2]
    exact P.drop f s out.1 nd na h

end Principal
end WeakUnits.Theta
