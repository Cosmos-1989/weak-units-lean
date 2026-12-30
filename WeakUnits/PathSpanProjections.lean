module
public import WeakUnits.DiscreteProjection
public import WeakUnits.PathSpanLeftLifts
public import WeakUnits.PathSpanComposition

@[expose] public section

/-! # Natural projections with lifts against all objectwise subcomplex inclusions -/
namespace WeakUnits.Theta.Positive.CommonSpan
open Site Pasting
open Ordinary (Change RelFun Relative Zigzag)
open Rect.Direct (category)
noncomputable section
universe i j
variable {C : Cat} {M : Pre C → Prop} (P : Theory M)
    {I : Ordinary.Relative.{i,j}} {A B E : Ordinary.RelFun I (category M)}
    (l : Ordinary.Change A E) (r : Ordinary.Change B E)
def Fibres (p : Change A B) := ∀ x y, TrivialFibration ((p.val x).val y)

theorem left_fibres : Fibres (projectLeft P l r) := fun x =>
  trivial_left _ _ (P.fibrant (A.obj x).property) (P.fibrant (B.obj x).property)
    (P.fibrant (E.obj x).property) ((weak_iff P _).mp (l.weak x)) ((weak_iff P _).mp (r.weak x))

theorem right_fibres : Fibres (projectRight P l r) := fun x =>
  trivial_right _ _ (P.fibrant (A.obj x).property) (P.fibrant (E.obj x).property)
    ((weak_iff P _).mp (l.weak x))

theorem compose_fibres {p : Change A B} {q : Change B E} (h : Fibres p) (k : Fibres q) :
    Fibres (follow P p q) := fun x y => TrivialFibration.seq (h x y) (k x y)

end
end WeakUnits.Theta.Positive.CommonSpan
