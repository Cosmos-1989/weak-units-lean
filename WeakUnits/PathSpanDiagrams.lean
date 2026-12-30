module
public import WeakUnits.PathSpanFunctor

@[expose] public section

/-! # The common span on arbitrary relative diagrams of models -/
namespace WeakUnits.Theta.Positive.CommonSpan
open Site Pasting
open Ordinary (Change RelFun Relative Zigzag)
open Rect.Direct (category)
noncomputable section
universe i j
variable {C : Cat} {M : Pre C → Prop} (P : Theory M)
    {I : Ordinary.Relative.{i,j}} {A B E : Ordinary.RelFun I (category M)}
    (l : Ordinary.Change A E) (r : Ordinary.Change B E)
def joint (x : I.Obj) : (category M).Obj :=
  ⟨obj (l.val x) (r.val x),
    models _ _ P (A.obj x).property (B.obj x).property (E.obj x).property⟩

def action {x y} (u : I.Hom x y) : (category M).Hom (joint P l r x) (joint P l r y) :=
  mapSpan (A.map u) (B.map u) (E.map u) (l.natural u).symm (r.natural u).symm

theorem one (x : I.Obj) :
    action P l r (I.one x) = (category M).one (joint P l r x) := by
  apply ext (f := l.val x) (g := r.val x)
  · exact congrArg (left (l.val x) (r.val x)).thenMap (A.one x)
  · exact congrArg (right (l.val x) (r.val x)).thenMap (B.one x)
  exact congrArg (fun z => (line (l.val x) (r.val x)).thenMap (onPaths z)) (E.one x)

theorem mul {x y z} (u : I.Hom x y) (v : I.Hom y z) :
    action P l r (I.mul u v) = (category M).mul (action P l r u) (action P l r v) := by
  apply ext (f := l.val z) (g := r.val z)
  · exact congrArg (left (l.val x) (r.val x)).thenMap (A.mul u v)
  · exact congrArg (right (l.val x) (r.val x)).thenMap (B.mul u v)
  exact congrArg (fun s => (line (l.val x) (r.val x)).thenMap (onPaths s)) (E.mul u v)

end
end WeakUnits.Theta.Positive.CommonSpan
