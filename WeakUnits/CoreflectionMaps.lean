module
public import WeakUnits.TestRaisedFaces

@[expose] public section

/-! # Unique strict representatives for maps into larger nerves -/
namespace WeakUnits.StrictTower
open Theta Theta.Site
noncomputable section
variable {V : Cartesian} {n : Nat} {X Y Z T : V.Obj} {x y z : (theta n).Obj}

namespace Tests
open DimensionChange
variable {P : Tests V n} {M : SetPre (theta n)}

namespace Coreflection
variable (r : Coreflection P M) {w : (theta n).Obj}

def image (f : V.Hom X r.obj) : NatMap (P.nerve X) M := (P.map f).seq r.out

theorem onto (h : P.ForFaces z w) (p : NatMap (P.nerve X) M) :
    ∃ f : V.Hom X r.obj, r.image f = p := by
  obtain ⟨q,k⟩ := r.lift p
  obtain ⟨f,rfl⟩ := h.full q
  exact ⟨f,k⟩

theorem injective (h : P.ForFaces z w) {f g : V.Hom X r.obj} (e : r.image f = r.image g) :
    f = g := h.faithful (r.detect e)

def eval (a : V.Hom (P.shape x) r.obj) : M.obj x := r.out.app a

theorem restrict (u : (theta n).hom x y) (a : V.Hom (P.shape y) r.obj) :
    r.eval (V.mul (P.on u) a) = M.res u (r.eval a) := r.out.natural u a

theorem eval_image (f : V.Hom X r.obj) (v : V.Hom (P.shape x) X) :
    r.eval (V.mul v f) = (r.image f).app v := rfl

theorem seq (a : V.Hom X Y) (f : V.Hom Y r.obj) :
    (P.map a).seq (r.image f) = r.image (V.mul a f) :=
  NatMap.ext fun v => congrArg r.out.app (V.assoc v a f)

theorem through_generators (k : BijAt r.out w) {I : Type} (b : I → M.obj w) :
    ∃ a : I → V.Hom (P.shape w) r.obj, ∀ i, r.eval (a i) = b i :=
  ⟨fun i => (k.2 (b i)).choose,fun i => (k.2 (b i)).choose_spec⟩

theorem parallel {z : (theta n).Obj} (j : BijAt r.out z)
    (u : (theta n).hom z w) (a : V.Hom (P.shape w) r.obj)
    (b : V.Hom (P.shape z) X) (f : V.Hom X r.obj)
    (e : M.res u (r.eval a) = (r.image f).app b) :
    V.mul (P.on u) a = V.mul b f :=
  j.1 ((r.restrict _ _).trans e)

end Coreflection

end Tests
end
end WeakUnits.StrictTower
