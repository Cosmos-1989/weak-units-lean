module
public import WeakUnits.LiftInverse

@[expose] public section

/-! # Transporting a path in a fibre when both endpoints vary -/
namespace WeakUnits.Pasting
open Theta (times)
open Cylinder (const)
variable {K L X Y Z : Simp} {U V W : Sub K} {n m k : Nat}

namespace KanFibration
open Track
variable {p : Map X Y} {a b c : Map K Y} {s : Map Y X}

variable {f g : Map K X}

def ContractibleAt (p : Map X Y) (s : Map Y X) (f : Map K X) :=
  ∃ H : Homotopy ((f.thenMap p).thenMap s) f,
    ∀ {n} (x : K.obj n) t, p.app (H.run x t) = p.app (f.app x)

abbrev sides (K : Simp) := (endAt (full K) 0).union (endAt (full K) 1)

theorem swapIn (x : (slab (slab K)).obj n) (h : (line (sides K)).has x) :
    ((endAt (full (slab K)) 0).union (endAt (full (slab K)) 1)).has
      (m := n) ((x.1.1,x.2),x.1.2) := h

noncomputable def sideSquare (p : Map X Y) (s : Map Y X) (H : Map (slab K) X) :
    PartialMap (line (sides K)) X where
  val x h := (faces ((H.thenMap p).thenMap s).partial H.partial).val _ (swapIn x h)
  natural u x h := (faces ((H.thenMap p).thenMap s).partial H.partial).natural u _ (swapIn x h)

theorem atLeft (p : Map X Y) (s : Map Y X) (H : Map (slab K) X) (x : K.obj n) (t : Arrow n 1) :
    (sideSquare p s H).val (m := n) ((x,const 0 n),t) (.inl ⟨trivial,rfl⟩) =
      s.app (p.app (H.app (x,t))) :=
  at_face ((H.thenMap p).thenMap s).partial H.partial (x,t) trivial

theorem atRight (p : Map X Y) (s : Map Y X) (H : Map (slab K) X) (x : K.obj n) (t : Arrow n 1) :
    (sideSquare p s H).val (m := n) ((x,const 1 n),t) (.inr ⟨trivial,rfl⟩) =
      H.app (x,t) := at_far ((H.thenMap p).thenMap s).partial H.partial (x,t) trivial

def floor (p : Map X Y) (H : Map (slab K) X) :
    PartialMap (line (full (slab K))) Y where
  val x _ := p.app (H.app (x.1.1,x.2))
  natural u x _ := (congrArg p.app (H.natural u (x.1.1,x.2))).trans (p.natural u _)

theorem sides_over (p : Map X Y) (s : Map Y X)
    (r : ∀ {n} (y : Y.obj n), p.app (s.app y) = y) (H : Map (slab K) X) :
    (sideSquare p s H).post p =
      (floor p H).restr (mono (show Below (sides K) (full _) from fun _ _ => trivial)) := by
  apply PartialMap.ext
  rintro n ⟨⟨x,u⟩,t⟩ (⟨_,e⟩|⟨_,e⟩)
  · change u = const 0 n at e
    subst u
    exact (congrArg p.app (atLeft p s H x t)).trans (r _)
  change u = const 1 n at e
  subst u
  exact congrArg p.app (atRight p s H x t)

end KanFibration
end WeakUnits.Pasting
