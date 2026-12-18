module
public import WeakUnits.SkeletonUnion

@[expose] public section

/-! # Sections over arbitrary simplicial sets from relative boundary fillers -/
namespace WeakUnits.Pasting
open Theta (times)
open Cylinder (const)
variable {K L X Y Z : Simp} {U V W : Sub K} {n m k : Nat}

variable {A B C D : Simp}
open Theta.Site (simplexMap)

namespace Skeleta
variable {p : Map X Y} {i : Below U V}

theorem attachBoundary (n) : Below (boundary n) (full (simplex n)) := fun _ _ => trivial

/-- A constraint on possible values of a section at each simplex. -/
abbrev Constraint (K X : Simp) := ∀ {n}, K.obj n → X.obj n → Prop

def assigned (r : Constraint K X) : Bundle K where
  data t := {v // r t v}
  link u _ _ a b := b.val = X.act u a.val

def Solvable (r : Constraint K X) : Prop :=
  ∀ {n} (t : K.obj n) (a : PartialMap (boundary n) X),
    (∀ {m} (u : Arrow m n) (h : (boundary n).has u), r (K.act u t) (a.val u h)) →
    ∃ b : PartialMap (full (simplex n)) X, b.restr (attachBoundary n) = a ∧
      ∀ {m} (u : Arrow m n), r (K.act u t) (b.val u trivial)

variable {r : Constraint K X}

def rim (q : (assigned r).Choice (sk K n)) (t : K.obj n) : PartialMap (boundary n) X where
  val u h := (q.val _ (drop (u := u) h t)).val
  natural := by
    intro l m u v h
    have e := q.ok u _ (drop (u := v) h t)
    have move {a b : K.obj l} (ha : (sk K n).has a) (hb : (sk K n).has b) (l : a = b) :
        (q.val a ha).val = (q.val b hb).val := by subst b; rfl
    exact (move _ _ (K.comp u v t).symm).trans e

theorem fills (s : Solvable r) : (assigned r).Fills := by
  intro n q t h
  obtain ⟨b,l,w⟩ := s t (rim q t) (fun u k => (q.val _ (drop k t)).property)
  exact ⟨⟨fun u => ⟨_,w u⟩,fun u z => Subtype.ext (val_eq l u ((old_iff h u).mp z)),
    fun v u => b.natural v u trivial⟩⟩

theorem sections (s : Solvable r) : ∃ q : Map K X, ∀ {n} (t : K.obj n), r t (q.app t) := by
  let a := Bundle.assemble (fills s)
  exact ⟨⟨fun t => (a.val t trivial).val,fun u t => a.ok u t trivial⟩,
    fun t => (a.val t trivial).property⟩

end Skeleta
end WeakUnits.Pasting
