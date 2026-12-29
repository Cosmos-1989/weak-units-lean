module
public import WeakUnits.DiagonalBoxFibrant
public import WeakUnits.DerivedModelTest

@[expose] public section

/-! # The diagonal of an objectwise weak equivalence of bisimplicial sets is a weak equivalence -/
namespace WeakUnits.Theta.Bisimplex
open Site Pasting
noncomputable section
namespace Total
variable {a b c k l m n : Nat} {X Y Z : Pre delta} {A B E K L S : Simp}

def curry (X : Pre delta) (K : Simp) :
    SimpIso (X.maps (box K)) (functions (diag X) K) where
  to := ⟨fun f => take f,fun _ _ => rfl⟩
  inv :=
    { app := fun f => give f
      natural := fun _ _ => Transform.ext fun _ _ _ => Map.ext fun _ => rfl }
  left := give_take
  right {n} f := take_give (X := X.tensor (simplex n)) f

theorem pre_formula (i : Transform X Y) (Z : Simp) :
    Functions.pre (diagMap i) Z = ((curry Y Z).inv.thenMap (i.into (box Z))).thenMap
      (curry X Z).to := by
  apply Map.ext
  intro n f
  exact (congrArg (fun g : Map (diag (Y.tensor (simplex n))) Z =>
    (diagMap (i.tensor (simplex n))).thenMap g) (take_give (X := Y.tensor (simplex n)) f).symm)

theorem diagonal_weak (i : Transform X Y) (w : ∀ t, WeakMap (i.val t)) :
    WeakMap (diagMap i) := by
  apply (weakMap_iff _).mpr
  intro Z k
  rw [pre_formula]
  have h := Positive.ObjectKan.weak_inverts (Positive.Theory.basic delta) w _ (injective_box k)
  exact ((HEquiv.of_iso (curry Y Z).symm).comp h).comp (.of_iso (curry X Z))

theorem diagonal_vertical (i : Transform X Y) (m : SmallObject.Mono i)
    (w : ∀ t, VerticalTest (i.val t)) : VerticalTest (diagMap i) :=
  KanTest.vertical ((weakMap_iff _).mp (diagonal_weak i
    (fun t => (weakMap_iff _).mpr (KanTest.of_extension (m t) (w t))))) (fun n => m n n)

end Total
end
end WeakUnits.Theta.Bisimplex
