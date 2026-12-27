module
public import WeakUnits.AlternatingRank

@[expose] public section

/-! # Relative extension to the walking isomorphism over any degenerate edge -/
namespace WeakUnits.Rezk.Kan
open Tamsamani Transfer
noncomputable section
open Classical
universe u v w z
namespace MG
variable {m n k l a b : Nat} {p q r : Shape 1}
open CSS (row rowMap spine walking origin)
open Rows (act)
variable {Z : Space.{1} 1} {T : Space.{u} 0}
namespace Pin
open Repeat
variable {A B D : Space.{0} 1} {a : Hom (row 1) A} {b : Hom (row 1) B} {i : Hom A B}
namespace Alternating
variable {d j : Nat}

theorem expansion : Expansion (Hom.id _) (alt 1) cells where
  mono := base_inj
  edge := by
    intro m s c
    change alt _ = s at c
    subst s
    refine Hom.ext fun x => funext fun j => Fin.ext ?_
    change ((0 : Fin (m+2)).val+(x.app j).val)%2 = (x.app j).val%2
    simp
  old := by
    intro m s c p k t d
    change alt _ = s at c
    subst s
    exact old t d
  new := by
    intro m s c p k t h
    change alt _ = s at c
    subst s
    exact fresh t h
  unique := by
    intro m s r c d p k t u h e
    change alt _ = s at c
    change alt _ = r at d
    subst s
    subst r
    exact ⟨rfl,rigid h (parity e)⟩
  covers := covers

theorem pinned (d : CSS.Complete Z) : Trivial (forget (Hom.id _) (alt 1) Z) :=
  expansion.trivial (fun m _ _ => horn_trivial d m)

end Alternating

abbrev walk := Alternating.alt 1
def arrow (Z : Space.{1} 1) : Hom (MapSpace walking Z) (layer Z 1) :=
  (restrict walk Z).comp (evaluateRow Z 1)

theorem eval_inv (m : Nat) (Z : Space.{1} 1) : Invertible (evaluateRow Z m) :=
  ⟨element Z m, (elem_id Z m).symm ▸ Homotopic.refl _, (row_id Z m).symm ▸ Homotopic.refl _⟩

theorem eval_fibre (m : Nat) (Z : Space.{1} 1) : FibreMap (evaluateRow Z m) := by
  intro t _ a b e
  refine ⟨b.comp (element Z m),?_,congrArg (Hom.comp b) (row_id Z m)⟩
  exact (congrArg (fun u => Hom.comp u (element Z m)) e.symm).trans
    (congrArg (Hom.comp a) (elem_id Z m))

theorem arrow_fibre (d : Fibrant Z) : FibreMap (arrow Z) :=
  fibre_seq (mono_power Alternating.base_inj d).zero (eval_fibre 1 Z)

end Pin

end MG

end
end WeakUnits.Rezk.Kan
