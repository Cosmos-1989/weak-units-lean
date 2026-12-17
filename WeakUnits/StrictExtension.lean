module
public import WeakUnits.PartUnion

@[expose] public section

/-! # Orthogonality of set-valued labels to a monomorphism -/
namespace WeakUnits.Theta.Site
variable {C : Cat} {X K : SetPre C} {A B D : Part X}

/-- Restriction on K-valued maps is bijective. -/
structure UniqueOn (K : SetPre C) (A B : Part X) : Prop where
  inc : Below A B
  onto : ∀ p : Label A K, ∃ q : Label B K, q.restr inc = p
  one : ∀ p q : Label B K, p.restr inc = q.restr inc → p = q

namespace UniqueOn
theorem refl (K : SetPre C) (A : Part X) : UniqueOn K A A :=
  ⟨fun _ h => h,fun p => ⟨p,rfl⟩,fun _ _ h => h⟩

theorem trans (l : UniqueOn K A B) (r : UniqueOn K B D) : UniqueOn K A D := by
  refine ⟨Below.trans l.inc r.inc,?_,fun p q h => r.one p q (l.one _ _ h)⟩
  intro p
  obtain ⟨q,rfl⟩ := l.onto p
  obtain ⟨t,rfl⟩ := r.onto q
  exact ⟨t,rfl⟩

theorem cancel (j : Below B D) (l : UniqueOn K A B) (t : UniqueOn K A D) :
    UniqueOn K B D := by
  refine ⟨j,?_,fun p q h => t.one p q (congrArg (fun r => Label.restr r l.inc) h)⟩
  intro p
  obtain ⟨q,h⟩ := t.onto (p.restr l.inc)
  exact ⟨q,l.one _ _ h⟩

end UniqueOn

namespace Attachment
variable {I : Type} {Y : I → SetPre C} {U : ∀ i, Part (Y i)} (J : Attachment A B Y U)

def cellLabel (l : Label B K) (i : I) : Label (full (Y i)) K where
  val s _ := l.val _ (J.land i s)
  natural f s _ := (l.congr _ _ ((J.atCell i).natural f s)).trans (l.natural f _ _)

def sideLabel (l : Label A K) (i : I) : Label (U i) K where
  val s k := l.val _ ((J.boundary i s).mpr k)
  natural f s k := (l.congr _ (A.stable f ((J.boundary i s).mpr k))
    ((J.atCell i).natural f s)).trans (l.natural f _ _)

theorem joint {p q : Label B K} (h : p.restr J.old = q.restr J.old)
    (k : ∀ i, J.cellLabel p i = J.cellLabel q i) : p = q := by
  apply Label.ext
  intro x s hs
  by_cases a : A.has s
  · exact Label.at_eq h s a
  obtain ⟨i,t,rfl⟩ := J.cover s hs a
  exact Label.at_eq (k i) t trivial

include J in
theorem uniqueOn (k : ∀ i, UniqueOn K (U i) (full (Y i))) : UniqueOn K A B := by
  refine ⟨J.old,?_,?_⟩
  · intro a
    have each (i) := (k i).onto (J.sideLabel a i)
    obtain ⟨p,u,_⟩ := J.pushout a (fun i => (each i).choose)
      (fun i s g => (Label.at_eq (each i).choose_spec s g).symm)
    exact ⟨p,u.1⟩
  intro p q e
  exact J.joint e fun i => (k i).one _ _ (congrArg (fun l => J.sideLabel l i) e)

end Attachment
end WeakUnits.Theta.Site
