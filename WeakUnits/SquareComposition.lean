module
public import WeakUnits.EnrichedSquares

@[expose] public section

/-! # Composition, identities and change of parameter for compatible pairs of maps -/
namespace WeakUnits.Theta.Positive.Comparisons
open Site
open WeakUnits.Pasting SmallObject
open Parameters (Maps const compose)
noncomputable section
variable {C : Cat} {K L : Simp} {n m : Nat}
variable {W X Y Z : Object C}

def unit (X : Object C) (n : Nat) : (squares X X).obj n :=
  ⟨const _ (Transform.id X.base),const _ (Transform.id X.target),rfl⟩

def join (f : (squares X Y).obj n) (g : (squares Y Z).obj n) :
    (squares X Z).obj n := by
  refine ⟨compose f.fst g.fst,compose f.snd g.snd,?_⟩
  exact (congrArg (fun q : Maps (simplex n) Y.base Z.target =>
    compose f.fst q) g.meet).trans
    (congrArg (fun q : Maps (simplex n) X.base Y.target => compose q g.snd) f.meet)

theorem left (f : (squares X Y).obj n) : join (unit X _) f = f :=
  Fork.Pair.ext rfl rfl

theorem right (f : (squares X Y).obj n) : join f (unit Y _) = f :=
  Fork.Pair.ext rfl rfl

theorem assoc (f : (squares W X).obj n) (g : (squares X Y).obj n)
    (h : (squares Y Z).obj n) : join (join f g) h = join f (join g h) :=
  Fork.Pair.ext rfl rfl

theorem reindex (u : Arrow m n) (f : (squares X Y).obj n) (g : (squares Y Z).obj n) :
    (squares X Z).act u (join f g) =
      join ((squares X Y).act u f) ((squares Y Z).act u g) := Fork.Pair.ext rfl rfl

def mul (X Y Z : Object C) : Map (times (squares X Y) (squares Y Z)) (squares X Z) :=
  ⟨fun t => join t.1 t.2,fun u t => (reindex u t.1 t.2).symm⟩

theorem projected (f : (squares X Y).obj n) (g : (squares Y Z).obj n) :
    (top X Z).app (join f g) = compose ((top X Y).app f) ((top Y Z).app g) ∧
    (bottom X Z).app (join f g) = compose ((bottom X Y).app f) ((bottom Y Z).app g) :=
  ⟨rfl,rfl⟩

end
end WeakUnits.Theta.Positive.Comparisons
