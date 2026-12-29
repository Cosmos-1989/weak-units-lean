module
public import WeakUnits.LocalStalkEquivalence
public import WeakUnits.LimitLifting

@[expose] public section

/-! # Kan-complex valued local systems on the category of simplices -/
namespace WeakUnits.Theta.Bisimplex
open Site Pasting
noncomputable section
namespace Total
variable {a b c k l m n : Nat} {X Y Z : Pre delta} {A B E K L S : Simp}
namespace SimplexIndex

abbrev Cell (S : Simp) := Σ n, S.obj n
abbrev Edge (x y : Cell S) := {u : Arrow x.1 y.1 // S.act u y.2 = x.2}

def category (S : Simp) : Ordinary.Category.{0,0} where
  Obj := Cell S
  Hom := Edge
  one x := ⟨Arrow.ident _,S.ident x.2⟩
  mul f g := ⟨f.val.comp g.val,(S.comp f.val g.val _).symm.trans
    ((congrArg (S.act f.val) g.property).trans f.property)⟩
  left _ := Subtype.ext rfl
  right _ := Subtype.ext rfl
  assoc _ _ _ := Subtype.ext rfl

abbrev Values (S : Simp) := Bar.Diagram (category S)
abbrev Change (D E : Values S) := Bar.Diagram.NatMap D E

structure Good (D : Values S) : Prop where
  kan : ∀ x, KanObject (D.obj x)
  localize : ∀ {x y} (f : Edge x y), HEquiv (D.res f)

def fibres (q : Transform X (base S)) : Values S where
  obj x := stalk q x.2
  res f := restrict q f.val f.property
  unit t := Subtype.ext (X.ident t.val)
  comp f g t := Subtype.ext (X.comp f.val g.val t.val)

theorem fibre_system (q : Transform X (base S)) :
    Good (fibres q) ↔ Columns X ∧ Local q := by
  constructor
  · intro h
    exact ⟨(columns_iff q).mpr fun n x => h.kan ⟨n,x⟩,fun {m n} u x =>
      h.localize (x := ⟨m,S.act u x⟩) (y := ⟨n,x⟩) ⟨u,rfl⟩⟩
  rintro ⟨k,c⟩
  refine ⟨fun x => (columns_iff q).mp k _ x.2,?_⟩
  rintro ⟨m,x⟩ ⟨n,y⟩ ⟨u,e⟩
  change Arrow m n at u
  change S.act u y = x at e
  subst x
  exact c u y

def induced {q : Transform X (base S)} {r : Transform Y (base S)}
    (a : Transform X Y) (e : a.thenMap r = q) : Change (fibres q) (fibres r) where
  val x := atStalk a e x.2
  natural f t := Subtype.ext (a.natural f.val t.val)

end SimplexIndex
end Total
end
end WeakUnits.Theta.Bisimplex
