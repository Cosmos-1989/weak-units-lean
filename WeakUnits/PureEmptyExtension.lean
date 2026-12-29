module
public import WeakUnits.PureHeightInclusion

@[expose] public section

/-! # The pure presheaf which is empty above its original height -/

namespace WeakUnits.Theta.Positive.PureSite.Extension
open Site Collapse
noncomputable section
variable {n k : Nat}
variable {x y z : Shapes n} {X Y : SetPre (siteCat n)}
    {A B D : Part X} {T : Pre (siteCat (n+1))}

inductive Value (X : SetPre (siteCat n)) : (siteCat (n+1)).Obj → Type
  | tag (x : Shapes n) : X.obj (some x) → Value X (inc x)

def lifted (f : (siteCat (n+1)).hom (inc x) (inc y)) (t : X.obj (some y)) : Value X (inc x) :=
  .tag x (X.res (up_full f).choose t)

def along {c : (siteCat (n+1)).Obj} (f : (siteCat (n+1)).hom c (inc y))
    (t : X.obj (some y)) : Value X c :=
  let m := closed f
  m.choose_spec ▸ lifted (x := m.choose) (y := y) (X := X) (m.choose_spec.symm ▸ f) t

theorem along_eq (f : Arrow x y) (t : X.obj (some y)) :
    along (X := X) (up f) t = Value.tag x (X.res f t) := by
  have d (b : Shapes n) (e : inc b = inc x) :
      (e ▸ lifted (X := X) (x := b) (y := y) (e.symm ▸ up f) t : Value X (inc x)) =
        Value.tag x (X.res f t) := by
    obtain rfl := inc_inj e
    change Value.tag _ (X.res (up_full (up f)).choose t) = _
    rw [up_inj (up_full (up f)).choose_spec]
  exact d _ (closed (up f)).choose_spec

def act : ∀ {c d}, (siteCat (n+1)).hom c d → Value X d → Value X c
  | _, _, f, .tag _ t => along f t

theorem act_tag (f : Arrow x y) (t : X.obj (some y)) :
    act (up f) (Value.tag (X := X) y t) = Value.tag x (X.res f t) :=
  along_eq f t

def extend (X : SetPre (siteCat n)) : SetPre (siteCat (n+1)) where
  obj := Value X
  res := act
  ident := by
    rintro _ ⟨x,t⟩
    rw [← up_unit,act_tag]
    exact congrArg (Value.tag x) (X.ident t)
  comp := by
    rintro c d _ f g ⟨z,t⟩
    obtain ⟨y,rfl⟩ := closed g
    obtain ⟨x,rfl⟩ := closed f
    obtain ⟨f,rfl⟩ := up_full f
    obtain ⟨g,rfl⟩ := up_full g
    rw [act_tag,act_tag,← up_comp,act_tag]
    exact congrArg (Value.tag x) (X.comp f g t)

end
end WeakUnits.Theta.Positive.PureSite.Extension
