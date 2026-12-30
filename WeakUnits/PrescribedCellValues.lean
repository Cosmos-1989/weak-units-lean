module
public import WeakUnits.PointLabels

@[expose] public section

/-! # Choosing extensions compatible with a specified parameter boundary -/
namespace WeakUnits.Theta.Site
variable {C : Cat} {K : SetPre C} {A : Part K} {T : Pre C}
    {Y : Pasting.Simp} {U V : Pasting.Sub Y}
/-- Exactness with empty parameter boundary gives a filler with no
prescribed values on the interior. -/
theorem Exact.unrestricted (e : Exact T A (full _)) (a : Label A (power T V)) :
    ∃ m : NatMap K (power T V), ∀ {x} (s : K.obj x) h, m.app s = a.val s h := by
  let j : Pasting.Below (Pasting.empty Y) V := fun _ h => False.elim h
  let b : Label (full K) (power T (Pasting.empty Y)) :=
    ⟨fun _ _ => ⟨fun _ h => False.elim h,fun _ _ h => False.elim h⟩,
      fun _ _ _ => Pasting.PartialMap.ext fun _ h => False.elim h⟩
  obtain ⟨m,g,_⟩ := e.choose_spec j a b
    (Label.ext fun _ _ => Pasting.PartialMap.ext fun _ h => False.elim h)
  exact ⟨m.flatten,fun s h => Label.at_eq g s h⟩

/-- A single choice on all inputs suffices. On a compatible square
the chosen map agrees with the specified restriction in parameter space. -/
theorem Exact.prescribed (e : Exact T A (full _)) (j : Pasting.Below U V)
    (a : Label A (power T V)) (b : NatMap K (power T U)) :
    ∃ m : NatMap K (power T V),
      (∀ {x} (s : K.obj x) h, m.app s = a.val s h) ∧
      ((∀ {x} (s : K.obj x) h, (test T j).app (a.val s h) = b.app s) →
        m.seq (test T j) = b) := by
  by_cases g : ∀ {x} (s : K.obj x) h, (test T j).app (a.val s h) = b.app s
  · obtain ⟨m,l,r⟩ := e.choose_spec j a b.label (Label.ext g)
    exact ⟨m.flatten,fun s h => Label.at_eq l s h,fun _ =>
      NatMap.ext fun s => Label.at_eq r s trivial⟩
  obtain ⟨m,h⟩ := e.unrestricted a
  exact ⟨m,h,fun w => False.elim (g w)⟩

end WeakUnits.Theta.Site
