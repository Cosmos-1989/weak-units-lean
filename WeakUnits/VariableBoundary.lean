module
public import WeakUnits.NaturalExtension
public import WeakUnits.FixedMapFibration

@[expose] public section

/-! # Allow the base of a relative lifting problem to depend on every parameter -/
namespace WeakUnits.Pasting.Fillers
open Theta (times)
variable {X Y K L H : Simp} {U : Sub K} {W : Sub L} {V : Sub H} {m n k : Nat}
  {p : Map X Y} {l : PartialMap U X}
def Uniform (p : Map X Y) (l : PartialMap U X) : Prop :=
  ∀ {L : Simp} (W : Sub L) (a : PartialMap (wall W U) X)
    (b : PartialMap (full (times L K)) Y),
    (∀ {m} (t : L.obj m) (s : K.obj m) h, a.val (t,s) (.inr h) = l.val s h) →
    a.post p = b.restr (fun _ _ => trivial) →
    ∃ q : PartialMap (full (times L K)) X, q.restr (fun _ _ => trivial) = a ∧ q.post p = b

theorem Uniform.extends {r : PartialMap (full K) Y} (h : Uniform p l) : Extensible p l r := by
  intro L W a e
  let b : PartialMap (full (times L K)) Y :=
    ⟨fun z _ => r.val z.2 trivial, fun v z _ => r.natural v z.2 trivial⟩
  obtain ⟨q,u,v⟩ := h W a b e.1 (PartialMap.ext e.2)
  exact ⟨q,u,fun z => val_eq v z trivial⟩

end WeakUnits.Pasting.Fillers
