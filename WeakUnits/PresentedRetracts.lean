module
public import WeakUnits.PresentedReflection
public import WeakUnits.KanMonos

@[expose] public section

/-! # Detecting the local objects among injectively fibrant diagrams -/

namespace WeakUnits.Theta.Positive.Theory
open Site SmallObject Entire
noncomputable section
variable {C : Cat} {M : Pre C → Prop} {X Y : Pre C} (P : Theory M)
include P

theorem retract (a : Transform X Y) (b : Transform Y X) (e : a.thenMap b = Transform.id _)
    (k : InjectiveFibrant X) (d : M Y) : M X := by
  apply P.criterion k
  intro j f
  obtain ⟨g,q⟩ := (P.extensions Y).mp d |>.2 j (f.thenMap a)
  exact ⟨g.thenMap b,(congrArg (fun t => Transform.thenMap t b) q).trans
    (congrArg (fun t => f.thenMap t) e)⟩

theorem unit_iff (k : InjectiveFibrant X) : Pointwise (P.unit X) ↔ M X := by
  refine ⟨fun u => ?_,P.on_model⟩
  obtain ⟨r,e⟩ := k (P.unit X) (P.mono X)
    (fun i => Pasting.KanTest.vertical (Pasting.KanTest.of_equiv (u i)) (P.mono X i))
    (Transform.id _)
  exact P.retract _ r e k (P.model _)

theorem invariant (a : Transform X Y) (h : InjectiveFibrant X) (k : InjectiveFibrant Y)
    (v : Pointwise a) : M X ↔ M Y := by
  have m := (P.detects a).mp (P.of_pointwise v)
  have w (i) : ((P.unit X).val i).thenMap ((P.map a).val i) =
      (a.val i).thenMap ((P.unit Y).val i) :=
    congrArg (fun t => Transform.val t i) (P.natural a)
  rw [← P.unit_iff h,← P.unit_iff k]
  constructor
  · intro t i
    apply Pasting.HEquiv.cancel_left (v i)
    rw [← w]
    exact (t i).comp (m i)
  intro t i
  apply Pasting.HEquiv.cancel_right (m i)
  rw [w]
  exact (v i).comp (t i)

end
end WeakUnits.Theta.Positive.Theory
