module
public import WeakUnits.TupleInvariance

@[expose] public section

/-! # Homotopic maps on large diagrams induce the same maps on components in every degree -/


namespace WeakUnits.Rezk.Kan
open Tamsamani Transfer
universe u v
variable {n : Nat} {X : Space.{u} n} {Y : Space.{v} n} {f g : Hom X Y} {p : Shape n}

theorem Homotopic.vertex_classes (h : Homotopic f g) (x : X.pt p 0) :
    cls Y (f.app x) = cls Y (g.app x) := by
  induction h with
  | refl => rfl
  | symm _ h => exact h.symm
  | trans _ _ h k => exact h.trans k
  | edge h =>
    let z := X.res (Op.ident p) (Delta.drop 1) x
    let w := h.app (p := p) (k := 1) (Delta.ident 1,z)
    have e (i : Fin 2) : atVertex Y i w = (evaluate h i).app x := by
      refine (h.nat (Op.ident p) (Delta.point i) (Delta.ident 1,z)).symm.trans ?_
      apply congrArg (fun t => h.app (p := p) (k := 0) (Delta.point i,t))
      unfold z
      rw [X.comp,Op.id_comp,Delta.comp_drop,← Delta.to_zero (Delta.ident 0),X.ident]
    rw [← e 0,← e 1]
    exact same_class _ _ _

theorem Homotopic.classes (h : Homotopic f g) (p : Shape n) : pcMap f p = pcMap g p := by
  funext x
  induction x using Quotient.inductionOn with
  | _ x => exact h.vertex_classes x

theorem Invertible.classes (d : Invertible f) (p : Shape n) :
    Function.Injective (pcMap f p) ∧ Function.Surjective (pcMap f p) := by
  obtain ⟨s,l,r⟩ := d
  have j : Function.LeftInverse (pcMap s p) (pcMap f p) := by
    intro x
    induction x using Quotient.inductionOn with
    | _ x => exact (l.vertex_classes x).symm
  have k : Function.RightInverse (pcMap s p) (pcMap f p) := by
    intro x
    induction x using Quotient.inductionOn with
    | _ x => exact (r.vertex_classes x).symm
  exact ⟨j.injective,k.surjective⟩

end WeakUnits.Rezk.Kan
