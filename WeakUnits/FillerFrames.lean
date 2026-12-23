module
public import WeakUnits.FillerSpace

@[expose] public section

/-! # Stability of the specified lifting property under a second parameter -/
namespace WeakUnits.Pasting.Fillers
open Theta (times)
variable {X Y K L H : Simp} {U : Sub K} {W : Sub L} {m n k : Nat}
  {p : Map X Y} {l : PartialMap U X} {r : PartialMap (full K) Y}

open Bar.Bifunctor
open Skeleta (boundary)

def replicate (n : Nat) {U : Sub K} (f : PartialMap U X) : PartialMap (Bar.Bifunctor.inner U n) X :=
  ⟨fun t h => f.val t.2 h,fun v t h => f.natural v t.2 h⟩

def large (L : Simp) (r : PartialMap (full K) X) : PartialMap (full (times L K)) X :=
  ⟨fun t _ => r.val t.2 trivial,fun u t _ => r.natural u t.2 trivial⟩

abbrev Shell (W : Sub L) (U : Sub K) (n : Nat) :=
  (sides (full (times L K)) n).union (Bar.Bifunctor.inner (wall W U) n)

def assoc (L K : Simp) (n : Nat) :
    Map (times (times (simplex n) L) K) (times (simplex n) (times L K)) :=
  ⟨fun t => (t.1.1,t.1.2,t.2),fun _ _ => rfl⟩

def back (L K : Simp) (n : Nat) :
    Map (times (simplex n) (times L K)) (times (times (simplex n) L) K) :=
  ⟨fun t => ((t.1,t.2.1),t.2.2),fun _ _ => rfl⟩

theorem shell (t : (times (times (simplex n) L) K).obj m)
    (h : (wall (wall (boundary n) W) U).has t) :
    (Shell W U n).has ((assoc L K n).app t) := by
  rcases h with (x|x)|x
  · exact .inl ⟨x,trivial⟩
  · exact .inr (.inl x)
  exact .inr (.inr x)

theorem unshell (t : (times (simplex n) (times L K)).obj m) (h : (Shell W U n).has t) :
    (wall (wall (boundary n) W) U).has ((back L K n).app t) := by
  rcases h with x|(x|x)
  · exact .inl (.inl x.1)
  · exact .inl (.inr x)
  exact .inr x

theorem extend_frame (k : Extensible p l r) {a : PartialMap (wall W U) X}
    (e : Fixed p l r a) (n : Nat) :
    Square.Extends p (inc (wall W U)) n (replicate n a) (replicate n (large L r)) := by
  intro t s v
  have g : Fixed p l r (t.pull (assoc L K n) (shell (W := W) (U := U))) := by
    exact ⟨fun z y h => (val_eq s (z.1,z.2,y) (.inr h)).trans (e.1 z.2 y h),
      fun z h => val_eq v _ (shell z h)⟩
  obtain ⟨q,d,b⟩ := k _ _ g
  exact ⟨q.pull (back L K n) (fun _ _ => trivial),
    PartialMap.ext fun z h => val_eq d _ (unshell z h),
    PartialMap.ext fun z _ => b ((back L K n).app z)⟩

def terminate (X : Simp) : Map X (discrete Unit) := ⟨fun _ => (),fun _ _ => rfl⟩

theorem Acyclic.trivial (k : Acyclic X) : TrivialFibration (terminate X) := by
  intro L V W i a b _
  obtain ⟨t,h⟩ := k V a
  exact ⟨t.partial.restr (inc W),PartialMap.ext h,PartialMap.ext fun _ _ => rfl⟩

theorem Acyclic.contraction (k : Acyclic X) : Nonempty (Contraction (terminate X)) :=
  TrivialFibration.contracts k.trivial

end WeakUnits.Pasting.Fillers
