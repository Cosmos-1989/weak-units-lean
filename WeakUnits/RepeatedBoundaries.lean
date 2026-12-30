module
public import WeakUnits.VariableBoundary

@[expose] public section

/-! # Stability under a second independent parameter boundary -/
namespace WeakUnits.Pasting.Fillers
open Theta (times)
variable {X Y K L H : Simp} {U : Sub K} {W : Sub L} {V : Sub H} {m n k : Nat}
  {p : Map X Y} {l : PartialMap U X}
theorem Uniform.iterate (h : Uniform p l) (a : PartialMap (wall W U) X)
    (v : ∀ {m} (t : L.obj m) (s : K.obj m) r, a.val (t,s) (.inr r) = l.val s r) :
    Uniform p a := by
  intro H V c b d e
  let c' : PartialMap (wall (wall V W) U) X :=
    ⟨fun z u => c.val (z.1.1,z.1.2,z.2) (or_assoc.mp u),
      fun f z u => c.natural f (z.1.1,z.1.2,z.2) (or_assoc.mp u)⟩
  let b' : PartialMap (full (times (times H L) K)) Y :=
    ⟨fun z _ => b.val (z.1.1,z.1.2,z.2) trivial,
      fun f z _ => b.natural f (z.1.1,z.1.2,z.2) trivial⟩
  obtain ⟨q,j,k⟩ := h (wall V W) c' b'
    (fun t s r => (d t.1 (t.2,s) (.inr r)).trans (v t.2 s r))
    (PartialMap.ext fun z u => val_eq e (z.1.1,z.1.2,z.2) (or_assoc.mp u))
  exact ⟨⟨fun z _ => q.val ((z.1,z.2.1),z.2.2) trivial,
    fun f z _ => q.natural f ((z.1,z.2.1),z.2.2) trivial⟩,
    PartialMap.ext fun z u => val_eq j ((z.1,z.2.1),z.2.2) (or_assoc.mpr u),
    PartialMap.ext fun z _ => val_eq k ((z.1,z.2.1),z.2.2) trivial⟩

end WeakUnits.Pasting.Fillers
