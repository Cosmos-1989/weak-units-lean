module
public import WeakUnits.PureEmptyExtension

@[expose] public section

/-! # Extending a family of sections and every nested inclusion to the next pure site -/

namespace WeakUnits.Theta.Positive.PureSite.Extension
open Site Collapse
noncomputable section
variable {n k : Nat}
variable {x y z : Shapes n} {X Y : SetPre (siteCat n)}
    {A B D : Part X} {T : Pre (siteCat (n+1))}

def EmptyEnd (X : SetPre (siteCat n)) := X.obj none → False

theorem noHigher {c : (siteCat (n+1)).Obj} (h : ∀ x : Shapes n, inc x ≠ c) :
    (extend X).obj c → False := by
  rintro ⟨x,_⟩
  exact h x rfl

theorem empty (X : SetPre (siteCat n)) : EmptyEnd (extend X) :=
  noHigher (fun _ => by intro h; cases h)

def has (A : Part X) : ∀ {c}, Value X c → Prop
  | _, .tag _ t => A.has t

def raise (A : Part X) : Part (extend X) where
  has := has A
  stable := by
    rintro c _ f ⟨y,t⟩ h
    obtain ⟨x,rfl⟩ := closed f
    obtain ⟨u,rfl⟩ := up_full f
    change has A (act (up u) (.tag y t))
    rw [act_tag]
    exact A.stable u h

theorem all (X : SetPre (siteCat n)) : raise (full X) = full (extend X) := by
  apply Part.ext
  rintro _ ⟨_,_⟩
  exact Iff.rfl

theorem below (i : Below A B) : Below (raise A) (raise B) := by
  rintro _ ⟨_,t⟩ h
  exact i t h

theorem below_iff (e : EmptyEnd X) : Below (raise A) (raise B) ↔ Below A B := by
  refine ⟨?_,below⟩
  rintro h (_|x) t w
  · exact (e t).elim
  exact h (.tag x t) w

def applyOn (g : NatMap X Y) : ∀ {c}, Value X c → Value Y c
  | _, .tag x t => .tag x (g.app t)

def map (g : NatMap X Y) : NatMap (extend X) (extend Y) where
  app := applyOn g
  natural := by
    rintro c _ f ⟨y,t⟩
    obtain ⟨x,rfl⟩ := closed f
    obtain ⟨u,rfl⟩ := up_full f
    change applyOn g (act (up u) (.tag y t)) = act (up u) (.tag y (g.app t))
    rw [act_tag,act_tag]
    exact congrArg (Value.tag x) (g.natural u t)

end
end WeakUnits.Theta.Positive.PureSite.Extension
