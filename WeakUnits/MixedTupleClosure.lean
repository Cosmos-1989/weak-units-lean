module
public import WeakUnits.MixedTopGenerators
public import WeakUnits.TupleCompleteness

@[expose] public section

/-! # Complete and truncated intermediate models on every prescribed tuple -/
namespace WeakUnits.Theta
open Site
namespace Positive
open Strings Collapse.Wreath
open Pasting (KanObject HEquiv SimpIso)
namespace Rect.Mixed
noncomputable section
open Outer (CompleteSegal)
open Prolong (lattice row_injective Segal)
open Prolong.Full (rows Regular Layer AxisComplete)
open Prolong.Full.InnerIndex (lane laneMap rise descend along fetch supply rowIso)
variable {n r : Nat} {C D : Cat} {V : Wide D} {W : Wide C}
open Pasting (Arrow Map)

open Assembly (fullProd project gather)
variable {I : Type} {M : Pre C → Prop} {Y : Pre (shape n (r+1))} {a : Nat}

theorem products (P : Theory M) {E : I → Pre C} (h : ∀ i, M (E i)) :
    M (fullProd E) := by
  apply P.criterion (Assembly.injective fun i => P.fibrant (h i))
  intro j f
  have e (i : I) := Theory.extends_of_trivial (P.valid (h i) j) (f.thenMap (project E i))
  exact ⟨gather fun i => (e i).choose,Transform.ext fun _ _ v =>
    funext fun i => SmallObject.apply_eq (e i).choose_spec v⟩

theorem CSS.pull {U Z : Pre (shape n r)} (h : CSS n r Z) (k : InjectiveFibrant U)
    (p : Transform U Z) (w : ∀ t, HEquiv (p.val t)) : CSS n r U := by
  obtain ⟨f,e⟩ := Row.span p (Transform.id U) w
    (fun _ => ⟨Pasting.identity _,.refl _,.refl _⟩) k
  exact h.transfer k f e

theorem CSS.tuple (h : CSS n (r+1) Y) (z : Tuple.Points (C := shape n r) Y a) :
    CSS n r (Tuple.fibre Y z) :=
  CSS.pull (products (Presentation.theory _ _) (E := fun i => Tuple.fibre Y (Tuple.edge z i))
    (fun _ => h.homs _)) (Tuple.injective h.fibrant z)
    (Tuple.segal Y z) (Tuple.segal_equiv h.fibrant h.1.spines z)

theorem Truncated.tuple (h : Truncated n (r+1) Y)
    (z : Tuple.Points (C := shape n r) Y a) : Truncated n r (Tuple.fibre Y z) := by
  have t := products (Presentation.bounded n r) (E := fun i => Tuple.fibre Y (Tuple.edge z i))
    (fun _ => h.homs _)
  have k := h.1.tuple z
  exact ⟨k,(bounded_iff k t.1 (Tuple.segal Y z) (Tuple.segal_equiv h.1.fibrant h.1.1.spines z)).mpr t.2⟩

end
end Rect.Mixed
end Positive
end WeakUnits.Theta
