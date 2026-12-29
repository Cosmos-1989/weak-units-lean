module
public import WeakUnits.CofreeLocalPanel
public import WeakUnits.HomotopyChange
public import WeakUnits.LiftEdge
public import WeakUnits.EntireDiagrams

@[expose] public section

/-! # Strict extension without changing the prescribed horizontal base -/
namespace WeakUnits.Theta.Bisimplex
open Site Pasting
noncomputable section
namespace Total
variable {a b c k l m n : Nat} {X Y Z : Pre delta} {A B E K L S : Simp}

open Positive (Related)

theorem rigid_base {a b : Transform X (base S)} (h : Related a b) : a = b := by
  apply Transform.ext
  intro m n s
  let val : Map (X.maps (base S)) (functions (X.obj m) ((base S).obj m)) :=
    ⟨fun q => q.val m,fun _ _ => rfl⟩
  have e : a.val m = b.val m := DiscreteTarget.rigid (D := S.obj m)
    (a := a.val m) (b := b.val m) (congrArg val.components h)
  exact congrArg (fun p => Map.app p s) e

theorem move_with_path {p : Map A B} (k : KanFibration p) {x : A.obj 0} {y : B.obj 0}
    (e : B.cls (p.app x) = B.cls y) : ∃ v, A.cls x = A.cls v ∧ p.app v = y := by
  let z : Map B (Pasting.discrete Unit) := ⟨fun _ => (),fun _ _ => rfl⟩
  have a : ∀ {u v}, Components.Path B.edges u v → Arc.Rel z u v := by
    intro u v h
    induction h with
    | step t =>
      obtain ⟨t,rfl,rfl⟩ := t
      exact .step (u := t) (p := z) ⟨(),rfl⟩ rfl rfl
    | rev _ h => exact .symm h
    | concat _ _ h k => exact h.trans k
  obtain ⟨v,c,w⟩ := Arc.lift_rel k (a (Quotient.exact e)) x rfl
  exact ⟨v,c.components,w⟩

theorem adjust (q : Transform X (base S)) (k : InjectiveFibrant X)
    {i : Transform Y Z} (m : SmallObject.Mono i) {a : Transform Y X} (b : Transform Z X)
    (e : Related (i.thenMap b) a) :
    ∃ t : Transform Z X, i.thenMap t = a ∧ t.thenMap q = b.thenMap q := by
  obtain ⟨v,f,g⟩ := move_with_path (p := i.into X) (x := b.plain) (y := a.plain)
    (Positive.Entire.kan m k) e
  have r : Related b (Transform.forget v) := by
    unfold Related
    rw [Transform.plain_forget]
    exact f
  exact ⟨Transform.forget v,congrArg Transform.forget g,rigid_base (r.symm.post q)⟩

theorem extend_up_to_path {i : Transform Y Z} (w : ∀ m, HEquiv (i.val m))
    (k : InjectiveFibrant X) (a : Transform Y X) :
    ∃ t : Transform Z X, Related (i.thenMap t) a := by
  obtain ⟨v,f⟩ := (Positive.Entire.into_equiv w k).onto a.plain
  rw [← Transform.plain_forget v] at f
  exact ⟨Transform.forget v,f⟩

end Total
end
end WeakUnits.Theta.Bisimplex
