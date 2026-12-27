module
public import WeakUnits.SegalReflector
public import WeakUnits.SmallKanDetection
public import WeakUnits.MarkedLift

@[expose] public section

/-! # Equivalence after reflection at any small family of monomorphisms -/

namespace WeakUnits.Theta.Positive.Entire.Localization
open Site SmallObject
open Pasting (Map HEquiv TrivialFibration)
noncomputable section
variable {C : Cat} {X Y Z T : Pre C} {I : Type} {J : I → Test C}

/-- The simplicial localization test at a family of monomorphisms. -/
def Inverts (J : I → Test C) (f : Transform X Y) :=
  ∀ T, Local J T → HEquiv (f.into T)

namespace Inverts
variable {f : Transform X Y} {g : Transform Y Z}

theorem comp (u : Inverts J f) (v : Inverts J g) : Inverts J (f.thenMap g) :=
  fun T k => (v T k).comp (u T k)

theorem cancel_left (u : Inverts J f) (w : Inverts J (f.thenMap g)) : Inverts J g :=
  fun T k => HEquiv.cancel_right (u T k) (w T k)

theorem cancel_right (v : Inverts J g) (w : Inverts J (f.thenMap g)) : Inverts J f :=
  fun T k => HEquiv.cancel_left (v T k) (w T k)

theorem unit (J : I → Test C) (X : Pre C) : Inverts J (η J X) :=
  fun _ k => HEquiv.of_trivial (universal J X k)

theorem on_map (J : I → Test C) (f : Transform X Y) :
    Inverts J (map J f) ↔ Inverts J f := by
  have h : (η J X).thenMap (map J f) = f.thenMap (η J Y) := Fill.natural _ _
  constructor
  · intro a
    apply cancel_right (unit J Y)
    rw [← h]
    exact (unit J X).comp a
  intro a
  apply cancel_left (unit J X)
  rw [h]
  exact a.comp (unit J Y)

theorem inverse (w : Inverts J f) (k : Local J X) (l : Local J Y) :
    ∃ g : Transform Y X, (X.maps X).cls (f.thenMap g).plain =
      (X.maps X).cls (Transform.id X).plain ∧
    (Y.maps Y).cls (g.thenMap f).plain = (Y.maps Y).cls (Transform.id Y).plain := by
  obtain ⟨g,e⟩ := (w X k).onto (Transform.id X).plain
  rw [← Transform.plain_forget g] at e
  exact ⟨Transform.forget g,e,(w Y l).one (congrArg (f.out X).components e)⟩

theorem pointwise (w : Inverts J f) (k : Local J X) (l : Local J Y) :
    ∀ t, HEquiv (f.val t) := by
  obtain ⟨g,a,b⟩ := w.inverse k l
  intro t
  let ev (U : Pre C) : Map (U.maps U) (Pasting.functions (U.obj t) (U.obj t)) :=
    ⟨fun v => v.val t,fun _ _ => rfl⟩
  exact ⟨g.val t,Pasting.Functions.pathMap (congrArg (ev X).components a),
    Pasting.Functions.pathMap (congrArg (ev Y).components b)⟩

theorem detects (J : I → Test C) (f : Transform X Y) :
    Inverts J f ↔ ∀ t, HEquiv ((map J f).val t) :=
  (on_map J f).symm.trans
    ⟨fun w => w.pointwise (local_obj _ _) (local_obj _ _),
      fun a _ k => Entire.into_equiv a k.injective⟩

end Inverts

end
end WeakUnits.Theta.Positive.Entire.Localization
