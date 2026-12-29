module
public import WeakUnits.FamilyLocalization
public import WeakUnits.SplitRepresentables

@[expose] public section

/-! # Test cartesian families by the individual transition maps between fibres -/
namespace WeakUnits.Theta.Bisimplex
open Site Pasting
noncomputable section
namespace Total
variable {a b c k l m n : Nat} {X Y Z : Pre delta} {A B E K L S : Simp}

variable {q : Transform X (base S)}

/-- The values may vary with the simplex. Every morphism in the
simplex category acts by a homotopy equivalence of the values. -/
def Local (q : Transform X (base S)) : Prop :=
  ∀ {m n} (u : Arrow m n) (x : S.obj n), HEquiv (restrict q u (x := x) rfl)

theorem local_of_cartesian (c : Cartesian q) : Local q :=
  fun u _ => restriction_equiv c u rfl

theorem injective_of_source (q : Transform X (base S)) (k : InjectiveFibrant X) :
    Injective q := by
  intro U V i m w a b e
  obtain ⟨g,rfl⟩ := k i m w a
  refine ⟨g,rfl,Transform.ext fun t _ z => ?_⟩
  have d := DiscreteTarget.unique (D := S.obj t) (m t) (w t)
    (a := (g.val t).thenMap (q.val t)) (b := b.val t)
    (congrArg (fun p => Transform.val p t) e)
  exact congrArg (fun p => Map.app p z) d

theorem point_fibration (k : InjectiveFibrant X) (i : Fin (n+1)) :
    KanFibration (comparison q (Arrow.pick i)) := by
  intro T U V j w a b e
  have mono : KanFibration (X.act (Arrow.pick i)) :=
    Positive.Entire.Saturation.fibration (C := delta) (Arrow.drop n)
      (Arrow.pick i) X (Arrow.ext fun _ h => (Nat.eq_zero_of_le_zero h).symm) k
  obtain ⟨l,s,d⟩ := mono j w a (b.post (Fork.first _ _))
    (congrArg (fun u => PartialMap.post u (Fork.first _ _)) e)
  let r := b.post (Fork.last _ _)
  have t : (l.post (q.val n)).asMap = r.asMap :=
    ComponentsOf.discrete_unique (D := S.obj n)
      (S := (⟨fun y => U.has y.val,fun f _ h => U.stable f h⟩ : Pasting.Sub V.toSimp))
      _ _ w (fun x h => (congrArg (q.val n).app (val_eq s x.val h)).trans
        (congrArg Fork.Pair.snd (val_eq e x.val h)))
  exact ⟨l,s,PartialMap.ext fun x h => Fork.Pair.ext (val_eq d x h)
    (congrArg (fun u : Map V.toSimp ((base S).obj n) => u.app ⟨x,h⟩) t)⟩

end Total
end
end WeakUnits.Theta.Bisimplex
