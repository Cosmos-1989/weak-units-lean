module
public import WeakUnits.StrictIdentityDetection

@[expose] public section

/-! # Top factorizations specified entirely by strict multiplication and identities -/
namespace WeakUnits.StrictTower.Globes
open Theta Theta.Site Theta.Collapse Theta.Collapse.Wreath Theta.Strings
noncomputable section
variable {V : Cartesian} {n : Nat} {A : Enriched V} {a b c : A.Obj}
    {D : Description V n} {F : Family V} {x : (theta n).Obj}

/-- Internal operations in any strict three-category, without a
choice of generators or a presentation of the category. -/
def Identity (T : (strict 3).Obj) (s : TopCells 3 T) :=
  s = topIdentity 2 T (side 3 2 false T s)

inductive StringOf (T : (strict 3).Obj) : List (TopCells 3 T) → TopCells 3 T → Prop
  | one {s : TopCells 3 T} : ¬ Identity T s → StringOf T [s] s
  | more {s t u : TopCells 3 T} {l : List (TopCells 3 T)} :
      ¬ Identity T s → StringOf T l t → axis₂ 0 T s t u → StringOf T (s::l) u

theorem StringOf.nonempty {T : (strict 3).Obj} {l : List (TopCells 3 T)} {a : TopCells 3 T}
    (h : StringOf T l a) : l ≠ [] := by
  cases h <;> exact List.cons_ne_nil _ _

theorem StringOf.nonidentity {T : (strict 3).Obj} {l : List (TopCells 3 T)} {a : TopCells 3 T}
    (h : StringOf T l a) : ∀ b ∈ l, ¬ Identity T b := by
  induction h with
  | one g => simpa using g
  | more g _ _ ih => exact List.forall_mem_cons.mpr ⟨g,ih⟩

namespace Internal.Computad
variable (P : Internal.Computad) {a : TopCells 3 P.T} {l : List (TopCells 3 P.T)}

theorem strict_strings : StringOf P.T l a ↔ P.Factorization l a := by
  constructor
  · intro h
    induction h with
    | one g => exact .one (mt (P.old_identity _).mp g)
    | more g _ e ih => exact .more (mt (P.old_identity _).mp g) ih e
  intro h
  induction h with
  | one g => exact .one (mt (P.old_identity _).mpr g)
  | more g _ e ih => exact .more (mt (P.old_identity _).mpr g) ih e

theorem string_count (h : StringOf P.T l a) :
    (P.top a).val.count = (l.map (fun b => (P.top b).val.count)).sum := by
  induction h with
  | one _ => exact (Nat.add_zero _).symm
  | more _ _ e ih => exact (P.count_sequence e).trans (congrArg (_ + ·) ih)

theorem string_bound (h : StringOf P.T l a) : l.length ≤ (P.top a).val.count := by
  induction h with
  | one g =>
    exact Nat.pos_of_ne_zero (mt (fun k => (P.old_identity _).mp ((P.old_count _).mpr k)) g)
  | @more s t u l g _ e ih =>
    have p := Nat.pos_of_ne_zero (mt (fun k => (P.old_identity s).mp ((P.old_count s).mpr k)) g)
    rw [List.length_cons,P.count_sequence e,Nat.add_comm]
    exact Nat.add_le_add p ih

theorem singleton : StringOf P.T [a] a ↔ ¬ Identity P.T a :=
  ⟨fun h => h.nonidentity a (List.mem_singleton_self _),.one⟩

end Internal.Computad

end
end WeakUnits.StrictTower.Globes
