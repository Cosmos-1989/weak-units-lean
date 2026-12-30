module
public import WeakUnits.RoofNormalization

@[expose] public section

/-! # Equations for strict roofs in a word localization -/
namespace WeakUnits.Ordinary.Relative
universe u v
variable {C : Relative.{u,v}} {A B D E : C.Obj}
    {P : ∀ {a b : C.Obj}, C.Hom a b → Prop}

theorem cancel_left {u : C.Hom E A} (e : C.weak u) {x y : C.loc.Hom A B}
    (h : C.loc.mul (C.embed.map u) x = C.loc.mul (C.embed.map u) y) : x = y := by
  let w := (C.invert u e).inv
  have t : C.loc.mul w (C.embed.map u) = C.loc.one A := (C.invert u e).counit
  have p := congrArg (fun z => C.loc.mul w z) h
  erw [← C.loc.assoc,← C.loc.assoc,t,C.loc.left,C.loc.left] at p
  exact p

def fraction (u : C.Hom E A) (v : C.Hom E B) (e : C.weak u) : C.loc.Hom A B :=
  C.loc.mul (C.invert u e).inv (C.embed.map v)

theorem fraction_comm (u : C.Hom E A) (v : C.Hom E B) (e : C.weak u) :
    C.loc.mul (C.embed.map u) (fraction u v e) = C.embed.map v := by
  have t : C.loc.mul (C.embed.map u) (C.invert u e).inv = C.loc.one E := (C.invert u e).unit
  unfold fraction
  erw [← C.loc.assoc,t,C.loc.left]

theorem fraction_eq {u : C.Hom E A} {v : C.Hom E B} (e : C.weak u) (z : C.loc.Hom A B) :
    fraction u v e = z ↔ C.loc.mul (C.embed.map u) z = C.embed.map v :=
  ⟨fun h => h ▸ fraction_comm u v e,fun h => cancel_left e ((fraction_comm u v e).trans h.symm)⟩

theorem refine_comm {x : C.loc.Hom A B} {u : C.Hom E A} {v : C.Hom E B}
    (t : C.loc.mul (C.embed.map u) x = C.embed.map v) (w : C.Hom D E) :
    C.loc.mul (C.embed.map (C.mul w u)) x = C.embed.map (C.mul w v) := by
  erw [C.embed.mul,C.loc.assoc,t,C.embed.mul]
  rfl

end WeakUnits.Ordinary.Relative
