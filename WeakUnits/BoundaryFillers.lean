module
public import WeakUnits.SpecifiedEnd
public import WeakUnits.FunctionComplex

@[expose] public section

/-! # The space of lifts with a prescribed restriction and base map -/
namespace WeakUnits.Pasting.Fillers
open Theta (times)
variable {X Y K L H : Simp} {U : Sub K} {W : Sub L} {m n k : Nat}
  {p : Map X Y} {l : PartialMap U X} {r : PartialMap (full K) Y}

def wall (W : Sub L) (U : Sub K) : Sub (times L K) where
  has t := W.has t.1 ∨ U.has t.2
  stable v _ h := h.imp (W.stable v) (U.stable v)

theorem inc (U : Sub K) : Below U (full K) := fun _ _ => trivial

def Fixed (p : Map X Y) (l : PartialMap U X) (r : PartialMap (full K) Y)
    (a : PartialMap (wall W U) X) :=
  (∀ {m} (t : L.obj m) (s : K.obj m) h, a.val (t,s) (.inr h) = l.val s h) ∧
  ∀ {m} (z : (times L K).obj m) h, p.app (a.val z h) = r.val z.2 trivial

/-- All parameter inclusions, with the prescribed part kept constant. -/
def Extensible (p : Map X Y) (l : PartialMap U X) (r : PartialMap (full K) Y) : Prop :=
  ∀ {L : Simp} (W : Sub L) (a : PartialMap (wall W U) X), Fixed p l r a →
    ∃ q : PartialMap (full (times L K)) X, q.restr (inc _) = a ∧
      ∀ {m} (z : (times L K).obj m), p.app (q.val z trivial) = r.val z.2 trivial

def solutions (p : Map X Y) (l : PartialMap U X) (r : PartialMap (full K) Y) :
    Sub (functions K X) where
  has q := ∀ {m} (s : K.obj m) (v : Arrow m _),
    (∀ h, q.app (s,v) = l.val s h) ∧ p.app (q.app (s,v)) = r.val s trivial
  stable u _ h := fun s v => h s (v.comp u)

def space (p : Map X Y) (l : PartialMap U X) (r : PartialMap (full K) Y) :=
  (solutions p l r).toSimp

def Acyclic (Z : Simp) : Prop :=
  ∀ {L : Simp} (W : Sub L) (a : PartialMap W Z), ∃ t : Map L Z,
    ∀ {m} (s : L.obj m) h, t.app s = a.val s h

theorem compatible (e : l.post p = r.restr (inc U)) {n} {s : K.obj n} (h : U.has s) :
    p.app (l.val s h) = r.val s trivial := val_eq e s h

end WeakUnits.Pasting.Fillers
