module
public import WeakUnits.FlagOrigin

@[expose] public section

/-! # The punctured total category over an arbitrary presentation of the punctured base -/
namespace WeakUnits.Join.Slots.Origin
open CutMaps Cutting Diagram.Pt
variable {B I : Thin} {E : Type} {S : Slots E B}
    (o : S.Origin) (R : E → E → Prop) (F : OrderIso I B.rest)
    (ev : Listed E) (b : FiniteOrder B) (j : ∀ x, Listed (S.J x))

theorem away (x : ((S.along F).diagram R).groth.Obj) : o.place R F x ≠ o.zero R := by
  rcases x with ⟨x,u⟩
  cases x with
  | cap => exact False.elim u
  | root f => exact fun e => o.start_nonzero R f (eq_of_heq (Sigma.mk.inj e).2)
  | slot i g =>
    intro e
    have t : (F.to i).val = o.point := (Sigma.mk.inj e).1
    exact (F.to i).property (t.symm ▸ o.first)

include b ev in
theorem covers (x : (Family.bundle S R).Obj) (h : ¬ (Family.bundle S R).First x) :
    ∃ y, o.place R F y = x := by
  rcases x with ⟨s,v⟩
  by_cases u : B.First s
  · obtain rfl := (Thin.first_iff b o.first s).mp u
    have d : v ≠ (S.diagram R).zero o.point := fun e =>
      h (e.symm ▸ o.first_zero R)
    obtain ⟨f,rfl⟩ := o.recover R ev v d
    exact ⟨⟨root f,trivial⟩,rfl⟩
  obtain ⟨i,e⟩ := F.onto ⟨s,u⟩
  have w : (F.to i).val = s := congrArg Subtype.val e
  subst s
  exact ⟨⟨slot i v,trivial⟩,rfl⟩

noncomputable def iso (o : S.Origin) (R : E → E → Prop) (F : OrderIso I B.rest)
    (ev : Listed E) (b : FiniteOrder B) (j : ∀ x, Listed (S.J x)) :
    OrderIso ((S.along F).diagram R).groth (Family.bundle S R).rest where
  to x := ⟨o.place R F x,fun h => o.away R F x
    ((Thin.first_iff (S.bundle_finite R ev b j) (o.first_zero R) _).mp h)⟩
  reflect x y := o.reflects R F x y
  inj := by
    intro x y e
    have eq : o.place R F x = o.place R F y := congrArg Subtype.val e
    have ord := (S.along F).finite R ev (F.finite (Thin.rest_finite b)) (fun i => j (F.to i).val)
    exact ord.antisymm _ _ ((o.reflects R F x y).mpr (by rw [eq]; exact (Family.bundle S R).refl _))
      ((o.reflects R F y x).mpr (by rw [eq]; exact (Family.bundle S R).refl _))
  onto := by
    rintro ⟨x,h⟩
    obtain ⟨y,e⟩ := o.covers R F ev b x h
    exact ⟨y,Subtype.ext e⟩

end WeakUnits.Join.Slots.Origin
