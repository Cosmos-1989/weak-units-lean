module
public import WeakUnits.TransportActiveLifts
public import WeakUnits.StrictPrincipal

@[expose] public section

/-! # The strict unique lifting test for a functor preserving decompositions -/
namespace WeakUnits.StrictTower.Description
open Theta Theta.Site Theta.Collapse
noncomputable section
variable {V : Cartesian} {n : Nat} (D : Description V n) {A B : V.Obj} {x y : (theta n).Obj}
/-- A strict square has a unique filler when the left side is a
functor of shapes preserving the total composite. -/
def LiftsDecompositions (F : V.Hom A B) : Prop :=
  ∀ {x y : (theta n).Obj} (u : V.Hom (D.shape x) (D.shape y)),
    V.mul (D.principal x) u = D.principal y →
    ∀ (a : V.Hom (D.shape x) A) (b : V.Hom (D.shape y) B), V.mul u b = V.mul a F →
    ∃ c : V.Hom (D.shape y) A, (V.mul u c = a ∧ V.mul c F = b) ∧
      ∀ d : V.Hom (D.shape y) A, V.mul u d = a → V.mul d F = b → d = c

theorem lifts_iff (F : V.Hom A B) :
    D.LiftsDecompositions F ↔ NerveStep.Pulls (D.tests.map F) := by
  constructor
  · intro h x a y f u b e
    obtain ⟨c,g,j⟩ := h (D.on f) ((D.active_iff_principal f).mp u) a b e
    exact ⟨c,g,fun d k => j d k.1 k.2⟩
  intro h x y u s a b e
  obtain ⟨f,rfl⟩ := D.on_full u
  obtain ⟨c,g,j⟩ := h a f ((D.active_iff_principal f).mpr s) b e
  exact ⟨c,g,fun d r t => j d ⟨r,t⟩⟩

theorem principal_lift {F : V.Hom A B} (h : D.LiftsDecompositions F)
    (a : D.Principal A) (b : V.Hom (D.shape y) B)
    (e : V.mul (D.principal y) b = V.mul a F) :
    ∃ c : V.Hom (D.shape y) A, (V.mul (D.principal y) c = a ∧ V.mul c F = b) ∧
      ∀ d : V.Hom (D.shape y) A, V.mul (D.principal y) d = a → V.mul d F = b → d = c :=
  h (D.principal y) ((D.active_iff_principal _).mp ((topGlobe n).active y)) a b e

end
end WeakUnits.StrictTower.Description
