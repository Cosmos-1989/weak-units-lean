module
public import WeakUnits.MultiplicationChoices

@[expose] public section

/-! # Whiskering and pairing in components of presheaf mapping spaces -/
namespace WeakUnits.Theta.Positive.RealizedProduct
open Pasting (Arrow HEquiv Homotopic)
open Pasting.Translation (hold evaluate flip cancel)
open Pasting.Coordinates (joint)
open Rect.Direct (component)
noncomputable section
variable {C : Cat} {X Y Z W : Pre C} {p : Transform W X} {q : Transform W Y}

def Same (f g : Transform X Y) : Prop := (X.maps Y).cls f.plain = (X.maps Y).cls g.plain

namespace Same
variable {f g b : Transform X Y}

theorem refl (f : Transform X Y) : Same f f := rfl
theorem symm (e : Same f g) : Same g f := Eq.symm e
theorem trans (e : Same f g) (d : Same g b) : Same f b := Eq.trans e d
theorem pre (e : Same f g) (u : Transform W X) : Same (u.thenMap f) (u.thenMap g) :=
  congrArg (u.into Y).components e
theorem post (e : Same f g) (u : Transform Y Z) : Same (f.thenMap u) (g.thenMap u) :=
  congrArg (u.out X).components e

def constant (k : Nat) (r : Transform X Z) : (X.maps Z).obj k where
  val t := ⟨fun u => (r.val t).app u.1,fun v u => (r.val t).natural v u.1⟩
  natural t u := r.natural t u.1

def pairLeft (r : Transform X Z) : Pasting.Map (X.maps Y) (X.maps (Y.prod Z)) :=
  ⟨fun s => Transform.pair s (constant _ r),fun _ _ => rfl⟩

def pairRight (r : Transform X Z) : Pasting.Map (X.maps Y) (X.maps (Z.prod Y)) :=
  ⟨fun s => Transform.pair (constant _ r) s,fun _ _ => rfl⟩

theorem fst (e : Same f g) (u : Transform X Z) : Same (f.pair u) (g.pair u) :=
  congrArg (pairLeft u).components e

theorem snd (e : Same f g) (u : Transform X Z) : Same (u.pair f) (u.pair g) :=
  congrArg (pairRight u).components e

theorem pair {u v : Transform X Z} (e : Same f g) (d : Same u v) :
    Same (f.pair u) (g.pair v) := (e.fst u).trans (d.snd g)

end Same

end
end WeakUnits.Theta.Positive.RealizedProduct
