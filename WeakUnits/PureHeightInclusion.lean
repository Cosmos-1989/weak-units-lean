module
public import WeakUnits.ShortSite

@[expose] public section

/-! # The real shapes of one pure height inside the next, without the formal terminal object -/

namespace WeakUnits.Theta.Positive.PureSite.Extension
open Site Collapse
noncomputable section
variable {n k : Nat}
abbrev Shapes (n : Nat) := Augmented.Shape (region n)
abbrev inc (x : Shapes n) : (siteCat (n+1)).Obj := some ((Lower.included n).obj x)
abbrev Arrow (x y : Shapes n) := (siteCat n).hom (some x) (some y)
variable {x y z : Shapes n}

def up (f : Arrow x y) : (siteCat (n+1)).hom (inc x) (inc y) :=
  ⟨(Lower.included n).map f.val,(Lower.included n).keep f.property⟩

theorem up_inj : Function.Injective (@up n x y) :=
  fun _ _ e => Subtype.ext ((Lower.embedding n).faithful (x := x.val) (y := y.val)
    (congrArg Subtype.val e))

theorem up_full (f : (siteCat (n+1)).hom (inc x) (inc y)) : ∃ u : Arrow x y, up u = f := by
  obtain ⟨g,h⟩ := (Lower.embedding n).full (x := x.val) (y := y.val) f.val
  have k : (site (n+1)).has ((Reduction.top n).i.map g) := h.symm ▸ f.property
  exact ⟨⟨g,(Lower.positive n g).mp k⟩,Subtype.ext h⟩

theorem up_unit (x : Shapes n) : up (x := x) (y := x) ((siteCat n).unit (some x)) =
    (siteCat (n+1)).unit (inc x) := Subtype.ext ((Lower.included n).ident x)

theorem up_comp (f : Arrow x y) (g : Arrow y z) :
    up (x := x) (y := z) ((siteCat n).mul f g) = (siteCat (n+1)).mul (up f) (up g) :=
  Subtype.ext ((Lower.included n).comp f.val g.val)

theorem inc_inj : Function.Injective (@inc n) :=
  fun _ _ e => Subtype.ext ((Lower.embedding n).injective
    (congrArg Subtype.val (Option.some.inj e)))

theorem closed {c : (siteCat (n+1)).Obj} (f : (siteCat (n+1)).hom c (inc y)) :
    ∃ x : Shapes n, inc x = c := by
  cases c with
  | none => cases f
  | some b =>
    have l := Lower.stable n f.val f.property (Reduction.low_obj n y.val)
    obtain ⟨x,h⟩ := (Lower.same n).onto ⟨b,l⟩
    exact ⟨x,congrArg some (congrArg Subtype.val h)⟩

end
end WeakUnits.Theta.Positive.PureSite.Extension
