module
public import WeakUnits.HorizontalBounds

@[expose] public section

/-! # Correcting a partial solution by a homotopy over its prescribed value -/
namespace WeakUnits.Rezk.Kan
open Tamsamani Transfer
noncomputable section
open Classical
universe u v w z
variable {n m k l : Nat} {p q r : Shape n}
variable {A : Space.{u} n} {B : Space.{v} n} {C : Space.{w} n} {D : Space.{z} n}
    {f : Hom A B} {g : Hom B C}

variable {U : Part C} {V : Part U.obj}
    {a : Hom U.obj A} {b : Hom C B} {s : Hom C A}

theorem relative_edge {T : Space.{w} n} {W : Part T} (l : Lift (box (boundary n) W) f)
    (u v : Hom T A) (e : u.comp f = v.comp f) (j : (incl W).comp u = (incl W).comp v) :
    ∃ h : Hom (cylinder T) A,
      evaluate h 0 = u ∧ evaluate h 1 = v ∧ h.comp f = (forget T).comp (u.comp f) := by
  let t : Hom (prod (time n) W.obj) A := (forget _).comp ((incl W).comp u)
  have d : Compatible (U := boundary n) (V := W) (endpoint u v) t := by
    intro p k x y
    change (chooseEnd u v (x.val.app 0)).app y.val = u.app y.val
    unfold chooseEnd
    split
    · rfl
    exact (app_eq j y).symm
  have w : (glue d).comp f = (incl _).comp ((forget T).comp (u.comp f)) := by
    apply Hom.ext
    rintro p k ⟨⟨i,x⟩,z⟩
    change Const i ∨ W.has x at z
    rcases z with h|h
    · refine (congrArg f.app (on_left (U := boundary n) (V := W)
        (lft := endpoint u v) (rgt := t) ⟨i,h⟩ x (.inl h))).trans ?_
      change f.app ((chooseEnd u v (i.app 0)).app x) = f.app (u.app x)
      unfold chooseEnd
      split
      · rfl
      exact (app_eq e x).symm
    exact congrArg f.app (on_right d i ⟨x,h⟩ (.inr h))
  obtain ⟨h,r,p⟩ := l _ _ w
  have y (i : Fin 2) : evaluate h i = chooseEnd u v i :=
    Hom.ext fun x => (app_eq r ⟨(atTime i _,x),.inl (fun _ => rfl)⟩).trans
      (on_left (U := boundary n) (V := W) (lft := endpoint u v) (rgt := t)
        ⟨atTime i _,fun _ => rfl⟩ x (.inl (fun _ => rfl)))
  exact ⟨h,y 0,y 1,p⟩

theorem adjust (d : FibreMap f) (l : Lift (box (boundary n) V) f)
    (e : a.comp f = (incl U).comp b) (t : s.comp f = b)
    (j : (incl V).comp ((incl U).comp s) = (incl V).comp a) :
    ∃ g : Hom C A, (incl U).comp g = a ∧ g.comp f = b := by
  obtain ⟨h,x,y,z⟩ := relative_edge l ((incl U).comp s) a
    ((congrArg (Hom.comp (incl U)) t).trans e.symm) j
  let u : Data C f 0 := ⟨s,(forget C).comp b,t⟩
  obtain ⟨w,⟨_,k⟩,r⟩ := u.lift d (S := U) h
    ⟨x,z.trans (congrArg (Hom.comp ((forget U.obj).comp (incl U))) t)⟩
  exact ⟨evaluate w 1,(congrArg (Hom.comp (atEnd 1 _)) r).trans y,
    congrArg (Hom.comp (atEnd 1 _)) k⟩

end
end WeakUnits.Rezk.Kan
