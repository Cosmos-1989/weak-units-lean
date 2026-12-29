module
public import WeakUnits.ObjectwiseTrivialMaps

@[expose] public section

/-! # Fibrant objects characterized by lifting against the local monomorphisms -/
namespace WeakUnits.Theta
open Site SmallObject
open Pasting (Simp Map Arrow HEquiv Homotopy Homotopic KanObject)
noncomputable section
open Classical
variable {C : Cat} {X Y Z T : Pre C} {x y : C.Obj} {n m : Nat}
    {I : Type} {J : I → Test C} {i : I}
namespace Positive.Theory
variable {M : Pre C → Prop} (P : Theory M)

theorem stable_extensions {a : Transform X Y} {V : Pre C}
    {i : Transform T V} {r : Transform V T} (e : i.thenMap r = Transform.id _)
    (h : Extends a V) : Extends a T := by
  intro f
  obtain ⟨s,l⟩ := h (f.thenMap i)
  exact ⟨s.thenMap r,Transform.ext fun x _ t =>
    (congrArg (r.val x).app (apply_eq l t)).trans (apply_eq e ((f.val x).app t))⟩

include P in
theorem stable_models {V : Pre C} {i : Transform T V} {r : Transform V T}
    (e : i.thenMap r = Transform.id _) (h : M V) : M T := by
  apply P.criterion
  · intro A B u l k
    exact stable_extensions e (P.fibrant h u l k)
  exact fun j => stable_extensions e (extends_of_trivial (P.valid h j))

include P in
theorem local_trivial {a : Transform X Y} (m : Mono a) (l : Local M a) (k : M T) :
    Pasting.TrivialFibration (a.into T) :=
  (Pasting.KanFibration.trivial_iff (Entire.kan m (P.fibrant k))).mpr (l _ k)

include P in
theorem fibrant_iff (T : Pre C) :
    M T ↔ ∀ {A B : Pre C} (i : Transform A B), Mono i → Local M i → Extends i T := by
  constructor
  · exact fun k _ _ _ m l => extends_of_trivial (P.local_trivial m l k)
  intro e
  obtain ⟨r,d⟩ := e _ (P.mono T) (P.unit_local T) (Transform.id T)
  exact P.stable_models d (P.model T)

include P in
theorem trivial_local {p : Transform X Y}
    (h : ∀ {A B : Pre C} (j : Transform A B), Mono j → Lifts j p) : Local M p :=
  P.of_pointwise (fun x => HEquiv.of_trivial (Bounded.Monos.trivial h x))

end Positive.Theory

end
end WeakUnits.Theta
