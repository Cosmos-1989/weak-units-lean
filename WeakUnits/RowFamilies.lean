module
public import WeakUnits.ShortSpineDescent

@[expose] public section

/-! # Using the full Segal test in a family of horizontal strings -/
namespace WeakUnits.Rezk.Kan
open Tamsamani Transfer
noncomputable section
open Classical
universe u v w z
namespace MG
variable {m n k l a b c : Nat} {p q r : Shape 1}
open CSS (row rowMap spine walking origin)
open Rows (act)
variable {Z : Space.{1} 1} {T : Space.{u} 0}

abbrev restrictSpine (u : Hom T (layer Z m)) :=
  (prodMap (incl (spine m)) (Hom.id (vert 1 T))).comp (Rows.realize u)

theorem as_map (u : Hom T (layer Z m)) :
    enclose (X := row m) (Rows.realize u) = u.comp (element Z m) := by
  apply Hom.ext
  intro p k x
  apply Hom.ext
  intro q l y
  exact (congrArg (act Z y.1).app (u.nat () y.2.2 x)).trans
    (Z.comp (op y.1) (Op.ident (key m)) (Delta.ident l) y.2.2 (u.app x))

theorem as_spine (u : Hom T (layer Z m)) :
    enclose (restrictSpine u) = (u.comp (element Z m)).comp (restrict (incl (spine m)) Z) :=
  congrArg (fun g => Hom.comp g (restrict (incl (spine m)) Z)) (as_map u)

theorem same_spine (d : CSS.Complete Z)
    {u v : Hom T (layer Z m)} (e : restrictSpine u = restrictSpine v) :
    Homotopic u v := by
  have k := ((CSS.tests _).mp d).2.1 m
  have t : (u.comp (element Z m)).comp (restrict (incl (spine m)) Z) =
      (v.comp (element Z m)).comp (restrict (incl (spine m)) Z) :=
    (as_spine u).symm.trans ((congrArg enclose e).trans (as_spine v))
  have h := k.invertible.reflect (s := u.comp (element Z m)) (t := v.comp (element Z m))
    (by rw [t]; exact .refl _)
  have p (a : Hom T (layer Z m)) : (a.comp (element Z m)).comp (evaluateRow Z m) = a :=
    congrArg (Hom.comp a) (row_id _ _)
  have w := h.post (evaluateRow Z m)
  rw [p,p] at w
  exact w

/-- The two conditions used to extend a pinned identity through the alternating
simplices of the walking isomorphism. Neither uses completeness. -/
def Spinal (X : Space.{v} 1) : Prop :=
  Fibrant X ∧ ∀ m, Trivial (restrict (incl (spine m)) X)

theorem spinal (d : CSS.Complete Z) : Spinal Z :=
  ⟨d.fibrant,((CSS.tests Z).mp d).2.1⟩

theorem Spinal.lift_spine (d : Spinal Z)
    (f : Hom (prod (spine m).obj (vert 1 T)) Z) :
    ∃ u : Hom T (layer Z m), restrictSpine u = f := by
  obtain ⟨s,t⟩ := section_of_lifts (d.2 m).lifts
  let v := (enclose f).comp s
  let u := v.comp (evaluateRow Z m)
  have e := (as_spine u).trans ((congrArg (fun w => Hom.comp w (restrict (incl (spine m)) Z))
    (congrArg (Hom.comp v) (elem_id Z m))).trans (Hom.ext (fun x => t ((enclose f).app x))))
  exact ⟨u,(unpack_enclose _).symm.trans ((congrArg unpack e).trans (unpack_enclose _))⟩

theorem lift_spine (d : CSS.Complete Z)
    (f : Hom (prod (spine m).obj (vert 1 T)) Z) :
    ∃ u : Hom T (layer Z m), restrictSpine u = f :=
  (spinal d).lift_spine f

end MG

end
end WeakUnits.Rezk.Kan
