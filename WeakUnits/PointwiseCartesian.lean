module
public import WeakUnits.LocalSystemCriterion

@[expose] public section

/-! # For injectively fibrant diagrams the vertex lifting and local-system tests agree -/
namespace WeakUnits.Theta.Bisimplex
open Site Pasting
noncomputable section
namespace Total
variable {a b c k l m n : Nat} {X Y Z : Pre delta} {A B E K L S : Simp}

variable {q : Transform X (base S)}

def assembleAlong (q : Transform X (base S)) (u : Arrow m n) :
    Map (Families.sum fun x : S.obj n => stalk q (S.act u x))
      (Fork.obj (q.val m) ((base S).act u)) :=
  ⟨fun t => ⟨t.2.val,t.1,t.2.property⟩,fun _ _ => rfl⟩

theorem along_equiv (q : Transform X (base S)) (u : Arrow m n) : HEquiv (assembleAlong q u) := by
  apply HEquiv.of_trivial
  apply TrivialFibration.of_bijective
  · rintro k ⟨x,t,h⟩ ⟨y,s,g⟩ e
    have j : x = y := congrArg Fork.Pair.snd e
    have l : t = s := congrArg Fork.Pair.fst e
    cases j
    cases l
    rfl
  exact fun _ t => ⟨⟨t.snd,t.fst,t.meet⟩,rfl⟩

theorem comparison_equiv (k : Injective q) (l : Local q) (u : Arrow m n) :
    HEquiv (comparison q u) :=
  by
    have d : (assemble q n).thenMap (comparison q u) =
        (Families.add fun x : S.obj n => restrict q u (x := x) rfl).thenMap (assembleAlong q u) :=
      Map.ext fun t => Fork.Pair.ext rfl t.2.property
    apply HEquiv.cancel_left (assemble_equiv q n)
    rw [d]
    exact (Families.add_equiv (l u) (stalk_kan k) (fun _ => stalk_kan k _)).comp (along_equiv q u)

theorem cartesian_iff (k : Injective q) : Cartesian q ↔ Local q :=
  ⟨local_of_cartesian,fun l _ i =>
    KanFibration.of_equivalence (point_fibration (source_fibrant k) i)
      (comparison_equiv k l _)⟩

end Total
end
end WeakUnits.Theta.Bisimplex
