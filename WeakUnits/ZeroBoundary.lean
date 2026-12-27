module
public import WeakUnits.BoundaryComponents

@[expose] public section

/-! # The boundary characterization of Kan zero-types -/

namespace WeakUnits.Pasting
open Theta (times)
open Cylinder (const)
variable {K L X Y Z : Simp} {U V W : Sub K} {n m k : Nat}

namespace Skeleta
variable {p : Map X Y}

theorem quotient_zero_lift (X : Simp) : Lifts X.quotient (attachBoundary 0) := by
  intro a b _
  obtain ⟨x,r⟩ := X.quotient_onto 0 (b.val (Arrow.ident 0) trivial)
  refine ⟨spell x,PartialMap.ext ?_,PartialMap.ext fun u _ =>
    (X.quotient.natural u x).trans (r.trans (constant_on_disk b u).symm)⟩
  intro n u h
  obtain ⟨_,l,_⟩ := smaller h
  exact False.elim (Nat.not_lt_zero _ l)

theorem end_only {u : Arrow m 1} (h : (boundary 1).has u) :
    u = const 0 m ∨ u = const 1 m := by
  obtain ⟨j,g,f⟩ := misses h
  rcases Nat.eq_zero_or_pos j with rfl|l
  · right
    refine Arrow.ext fun i hi => ?_
    have := f i hi
    have := u.bound i hi
    change _ = 1
    omega
  left
  refine Arrow.ext fun i hi => ?_
  have := f i hi
  have := u.bound i hi
  change _ = 0
  omega

theorem spells_edge (a : PartialMap (boundary 1) X) {z : X.obj 1}
    (h : ∀ i, Arc.atEnd z i = a.val (const i 0)
      (on_boundary 1 1 (Nat.le_refl _) (by decide) _ trivial)) :
    (spell z).restr (attachBoundary 1) = a := by
  apply PartialMap.ext
  intro n u w
  have e (i : Fin 2) (v : (boundary 1).has (const i n)) :
      X.act (const i n) z = a.val (const i n) v :=
    (X.comp (Arrow.drop n) (const i 0) z).symm.trans
      ((congrArg (X.act (Arrow.drop n)) (h i)).trans
        (a.natural (Arrow.drop n) (const i 0) (on_boundary 1 1 (Nat.le_refl _)
          (by decide) _ trivial)).symm)
  rcases end_only w with rfl | rfl
  · exact e 0 w
  exact e 1 w

theorem quotient_one_lift (k : KanObject X) : Lifts X.quotient (attachBoundary 1) := by
  intro a b e
  have h (i : Fin 2) : (boundary 1).has (const i 0) :=
    on_boundary 1 1 (Nat.le_refl _) (by decide) _ trivial
  have r (i) : X.cls (a.val (const i 0) (h i)) = b.val (Arrow.ident 1) trivial :=
    (X.quotient_zero _).symm.trans ((val_eq e (const i 0) (h i)).trans (constant_on_disk b _))
  obtain ⟨z,l,t⟩ := Families.lift_eq k ((r 0).trans (r 1).symm)
  have q : (spell z).restr (attachBoundary 1) = a := by
    apply spells_edge
    intro i
    have : i = 0 ∨ i = 1 := by omega
    rcases this with rfl|rfl
    · exact l
    exact t
  have c : X.quotient.app z = b.val (Arrow.ident 1) trivial :=
    (congrArg X.cls l).trans (r 0)
  exact ⟨_,q,PartialMap.ext fun u _ => (X.quotient.natural u z).trans
    (c.trans (constant_on_disk b u).symm)⟩

theorem zero_iff (k : KanObject X) : Truncated X ↔ FillAbove 2 X := by
  refine ⟨fill_of_truncated,fun h => trivial_iff.mpr ?_⟩
  intro n
  match n with
  | 0 => exact quotient_zero_lift X
  | 1 => exact quotient_one_lift k
  | n+2 => exact quotient_of_fill h (by omega)

end Skeleta
end WeakUnits.Pasting
