module
public import WeakUnits.RaisedComparison
public import WeakUnits.PureFactors

@[expose] public section

/-! # Recognition of an extension by the empty set from its restrictions and the highest globe -/

namespace WeakUnits.Theta.Positive.PureSite.Extension
open Site Collapse
noncomputable section
variable {n k : Nat}
variable {x y z : Shapes n} {X Y : SetPre (siteCat n)}
    {A B D : Part X} {T : Pre (siteCat (n+1))}

variable {Z : SetPre (siteCat (n+1))}

theorem tag_onto (u : (extend X).obj (inc x)) : ∃ s, u = Value.tag x s := by
  have g : ∀ {c} (v : Value X c) (a : c = inc x), ∃ s, a ▸ v = Value.tag x s := by
    rintro _ ⟨y,t⟩ a
    obtain rfl := inc_inj a
    exact ⟨t,rfl⟩
  exact g u rfl

theorem from_below (k : EmptyEnd Z) (h : Z.obj (peak (n+1)) → False)
    {c} (t : Z.obj c) : ∃ x : Shapes n, inc x = c := by
  cases c with
  | none => exact (k t).elim
  | some b =>
    have g : low (n+1) (some b) := Classical.byContradiction fun u => h (Term.total u t)
    obtain ⟨x,j⟩ := (Lower.same n).onto ⟨b,g⟩
    exact ⟨x,congrArg some (congrArg Subtype.val j)⟩

structure Slice (X : SetPre (siteCat n)) (Z : SetPre (siteCat (n+1))) where
  atShape : ∀ x : Shapes n, X.obj (some x) → Z.obj (inc x)
  natural : ∀ {x y} (f : Arrow x y) t,
    atShape x (X.res f t) = Z.res (up f) (atShape y t)
  injective : ∀ x, Function.Injective (atShape x)
  surjective : ∀ x, Function.Surjective (atShape x)

namespace Slice
variable (s : Slice X Z)

def eval : ∀ {c}, Value X c → Z.obj c
  | _,.tag x t => s.atShape x t

def includeBelow : NatMap (extend X) Z where
  app := s.eval
  natural := by
    rintro c _ f ⟨y,t⟩
    obtain ⟨x,rfl⟩ := closed f
    obtain ⟨u,rfl⟩ := up_full f
    exact (congrArg s.eval (act_tag (X := X) u t)).trans (s.natural u t)

theorem mono (c) : Function.Injective (s.includeBelow.app (x := c)) := by
  rintro ⟨x,t⟩ v h
  obtain ⟨w,rfl⟩ := tag_onto v
  exact congrArg (Value.tag x) (s.injective _ h)

def identify (k : EmptyEnd Z) (h : Z.obj (peak (n+1)) → False) : SetIso (extend X) Z :=
  SetIso.ofBijective s.includeBelow s.mono (by
    intro c t
    obtain ⟨x,rfl⟩ := from_below k h t
    obtain ⟨u,rfl⟩ := s.surjective x t
    exact ⟨Value.tag x u,rfl⟩)

end Slice

end
end WeakUnits.Theta.Positive.PureSite.Extension
