module
public import WeakUnits.CompleteDegeneracy

@[expose] public section

/-! # Changing the last end of a path family while fixing its start and prescribed subfamily -/
namespace WeakUnits.Pasting
open Theta (times)
open Cylinder (const)
variable {K L X Y Z : Simp} {U V W : Sub K} {n m k : Nat}

namespace Track

variable (u : Below U V) (p : PartialMap (line V) X) (g : PartialMap (line V) X)

def pullEnd (g : PartialMap (line V) X) : PartialMap (line (endAt V 1)) X where
  val t h := g.val (t.1.1,t.2) h.1
  natural f t h := g.natural f (t.1.1,t.2) h.1

def guard (U V : Sub K) := (line U).union (endAt V 0)
def wall (U V : Sub K) := (guard U V).union (endAt V 1)

theorem includeWall (u : Below U V) : Below (wall U V) (line V) :=
  fun t h => h.elim (base u t) And.left

def Stationary : Prop :=
  ∀ {n} (x : K.obj n) (h : U.has x) (s : Arrow n 1),
    g.val (m := n) (x,s) (u x h) = (along p 1).val x (u x h)

theorem matching (a : Stationary u p g) :
    (cylinder (p.restr (base u))).EqualOn (pullEnd g) := by
  rintro n ⟨⟨x,t⟩,s⟩ (h|h) ⟨v,w⟩
  · change t = const 1 n at w
    subst t
    exact (a _ h s).symm
  exact (disjoint _ (h.2.symm.trans w)).elim

theorem move_end (k : KanObject X) (a : Stationary u p g) (e : along g 0 = along p 1) :
    ∃ q : PartialMap (line V) X, q.restr (mono u) = p.restr (mono u) ∧
      along q 0 = along p 0 ∧ along q 1 = along g 1 := by
  let b := cylinder (p.restr (base u))
  let c := pullEnd g
  have w : b.EqualOn c := matching u p g a
  let r : PartialMap (line (wall U V)) X := b.glue c w
  have f : along r 0 = p.restr (includeWall u) := by
    apply PartialMap.ext
    rintro n ⟨x,t⟩ (h|⟨v,l⟩)
    · exact b.first c w ((x,t),const 0 _) h
    change t = const 1 n at l
    subst t
    exact (b.second c w ((x,const 1 _),const 0 _) ⟨v,rfl⟩).trans (val_eq e x v)
  obtain ⟨H,z,_⟩ := extend k (includeWall u) r p f
  refine ⟨along H 1,?_,?_,?_⟩
  · apply PartialMap.ext
    intro n t h
    exact (val_eq z (t,const 1 _) (.inl (.inl h))).trans (b.first c w _ (.inl h))
  · apply PartialMap.ext
    intro n x h
    exact (val_eq z ((x,const 0 _),const 1 _) (.inl (.inr ⟨h,rfl⟩))).trans
      (b.first c w _ (.inr ⟨h,rfl⟩))
  apply PartialMap.ext
  intro n x h
  exact (val_eq z ((x,const 1 _),const 1 _) (.inr ⟨h,rfl⟩)).trans
    (b.second c w _ ⟨h,rfl⟩)

end Track
end WeakUnits.Pasting
