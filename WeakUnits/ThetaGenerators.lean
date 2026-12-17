module
public import WeakUnits.ThetaCollapseDrop
public import WeakUnits.ProperParts

@[expose] public section

/-!
# Attaching a family of generating globes

An active map to a globe is a split epimorphism. Thus pulling back
distinct nondegenerate generating cells along active maps has no
identifications, by uniqueness of the collapse. The attaching maps may
identify boundary faces. The resulting union is a pushout within the
ambient presheaf and in particular its map into that presheaf is monic.
-/

namespace WeakUnits.Theta

def GlobeSplit {C : Cat} (S : Support C) : Prop :=
  ∀ {x z} (f : C.hom x z), S.globe z → S.active f → Split f

namespace Collapse.Wreath
open WeakUnits.Pasting Support.Wreath

/-- Select the two endpoints when the target has a single edge,
and the first vertex when it has none. -/
theorem endpoint_section {m n : Nat} (p : Arrow m n) (h : Support.Ordinal.Active p)
    (one : n ≤ 1) : ∃ u, Sec u p := by
  let u : Arrow n m := {
    atV i _ := if i = 0 then 0 else m
    bound _ _ := by split <;> omega
    mono _ _ _ _ _ := by split <;> (try split) <;> omega }
  refine ⟨u,Arrow.ext ?_⟩
  intro i hi
  by_cases e : i = 0
  · subst i
    exact h.1
  · have eq : i = 1 := by omega
    subst i
    exact h.2.trans (show n = 1 by omega)

theorem wreathSplit {C : Cat} {S : Support C} (H : Collapse C S) (G : GlobeSplit S) :
    GlobeSplit (Support.wreathSystem S) := by
  classical
  intro X Y p hy hp
  change Shape C at X Y
  change Hom X Y at p
  change Globe S Y at hy
  change Active S p at hp
  obtain ⟨u,h⟩ := endpoint_section _ hp.1 hy.1
  have each (i j) (e : Cross p.outer i j) := G _ (hy.2 j) (hp.2 i j e)
  let f := fun j i (_ : Cross u j i) =>
    if e : Cross p.outer i j then Classical.choose (each i j e)
    else Classical.choice (H.connected (Y.slot j) (X.slot i))
  refine ⟨⟨u,f⟩,liftSec (p := p) h f ?_⟩
  intro i j e
  simp only [f,dite_eq_left e]
  exact Classical.choose_spec (each i j e)

end Collapse.Wreath

theorem thetaGlobeSplit (n : Nat) : GlobeSplit (Support.thetaSystem n) := by
  induction n with
  | zero => exact fun _ _ _ => ⟨(),rfl⟩
  | succ n ih => exact Collapse.Wreath.wreathSplit (Collapse.thetaClosed n) ih

open Site
variable {C : Cat} {S : Support C} {X : SetPre C} {L : Part X} {I : Type} {z : C.Obj}

/-- The generating cells of a fixed dimension and their boundary in L. -/
structure Generators (S : Support C) (L : Part X) (I : Type) (z : C.Obj) where
  globe : S.globe z
  label : I → X.obj z
  distinct : ∀ i j, label i = label j → i = j
  nd : ∀ i, Collapse.Nondegenerate S X (label i)
  outside : ∀ i, ¬ L.has (label i)
  boundary : ∀ i {x} (f : C.hom x z), ¬ S.active f → L.has (X.res f (label i))

namespace Generators
variable (D : Generators S L I z) (H : Collapse C S) (G : GlobeSplit S)

/-- The union of the previous stage and all generating cells. -/
def generated : Part X where
  has s := L.has s ∨ ∃ i f, X.res f (D.label i) = s
  stable f s := by
    rintro (h|⟨i,g,rfl⟩)
    · exact .inl (L.stable f h)
    · exact .inr ⟨i,C.mul f g,(X.comp f g _).symm⟩

def chart (i : I) : NatMap (yo z) X where
  app f := X.res f (D.label i)
  natural f g := (X.comp f g _).symm

include G in
theorem boundary_iff (i : I) {x} (f : C.hom x z) :
    L.has (X.res f (D.label i)) ↔ (S.proper z).has f := by
  rw [S.proper_iff]
  refine ⟨?_,D.boundary i f⟩
  intro h hf
  obtain ⟨s,hs⟩ := G f D.globe hf
  have u := L.stable s h
  rw [X.comp,hs,X.ident] at u
  exact D.outside i u

include H G in
theorem separate (i j : I) {x} (s t : C.hom x z)
    (hs : ¬ (S.proper z).has s) (ht : ¬ (S.proper z).has t)
    (e : X.res s (D.label i) = X.res t (D.label j)) : i = j ∧ s = t := by
  have ps := G s D.globe (Classical.byContradiction (fun h => hs ((S.proper_iff s).mpr h)))
  have pt := G t D.globe (Classical.byContradiction (fun h => ht ((S.proper_iff t).mpr h)))
  obtain ⟨_,u,v⟩ := H.unique ps pt (D.nd i) (D.nd j) e
  exact ⟨D.distinct _ _ (eq_of_heq v),eq_of_heq u⟩

noncomputable def attach (H : Collapse C S) (G : GlobeSplit S) :
    Attachment L D.generated (fun _ : I => yo z) (fun _ => S.proper z) where
  atCell := D.chart
  old _ h := .inl h
  land i f := .inr ⟨i,f,rfl⟩
  boundary i f := D.boundary_iff G i f
  cover _ h out := h.resolve_left out
  separate i j s t hs ht e := by
    obtain ⟨rfl,rfl⟩ := D.separate H G i j s t hs ht e
    rfl

theorem pushout (H : Collapse C S) (G : GlobeSplit S) {K : SetPre C}
    (a : Label L K) (b : ∀ _ : I, Label (full (yo z)) K)
    (agree : (D.attach H G).Agrees a b) :
    ∃ l : Label D.generated K, (D.attach H G).Extends a b l ∧
      ∀ l', (D.attach H G).Extends a b l' → l' = l :=
  (D.attach H G).pushout a b agree

end Generators
end WeakUnits.Theta
