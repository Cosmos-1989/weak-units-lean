module
public import WeakUnits.TamRecCriterion

@[expose] public section

/-! # Cancellation against a fully faithful Tamsamani equivalence -/

namespace WeakUnits.Tamsamani.Recursive.Essential
open Transfer
universe u
variable {n : Nat} {X Y Z : Space.{u} n} {f : Hom X Y} {g : Hom Y Z}

/-- Reflection on isomorphism classes is the only use of the Segal
hypothesis in right cancellation. No object-surjectivity is needed. -/
theorem cancel_right (b : T Y) (c : T Z) (e : DK g) (w : DK (f.comp g)) : DK f := by
  induction n with
  | zero => exact iso_comp_right w e
  | succ n ih =>
    constructor
    · intro y
      obtain ⟨x,h⟩ := w.1 (g.app y)
      exact ⟨x,reflected _ b c e (f.app x) y h⟩
    · intro t
      let s : Tuple Y 1 := fun i => f.app (t i)
      exact ih (f := fibreNat f t) (g := fibreNat g s)
        (fibre_T b s) (fibre_T c _) (e.2 s) (w.2 t)

/-- The two middle targets need only satisfy the recursive tuple test. -/
theorem fibre_cancel_right (b : Input Y) (c : Input Z)
    (e : FibreDK g) (w : FibreDK (f.comp g)) : FibreDK f := by
  have t := (detect _).mp w
  rw [mapD_comp] at t
  exact (detect f).mpr (cancel_right ((detect_T _).mp b) ((detect_T _).mp c)
    ((detect g).mp e) t)

theorem fibre_iso (e : Iso f) : FibreDK f :=
  (detect f).mpr (of_iso (iso_discrete (iso_H e)))

theorem fibre_transport {U V : Space.{u} n} (q : Hom U V)
    (l : Hom X U) (r : Hom Y V) (hl : Iso l) (hr : Iso r)
    (s : f.comp r = l.comp q) : FibreDK f ↔ FibreDK q := by
  have t := congrArg mapD s
  rw [mapD_comp,mapD_comp] at t
  rw [detect,detect]
  exact transport _ _ _ (iso_discrete (iso_H hl)) (iso_discrete (iso_H hr))
    (fun x => congrArg (fun a => a.app x) t.symm)

end WeakUnits.Tamsamani.Recursive.Essential
