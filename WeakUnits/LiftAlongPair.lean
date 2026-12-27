module
public import WeakUnits.LargeVerticalPaths
public import WeakUnits.LargeCylinderLift

@[expose] public section

/-! # Transport of extension problems along paths of pairs -/

namespace WeakUnits.Rezk.Kan.Horns
open Tamsamani Transfer
noncomputable section
universe u v w
variable {n m k l : Nat}

variable {B : Space.{w} n} {S : Part B} {X : Space.{u} n} {Y : Space.{v} n}
    {f : Hom X Y}

/-- A path of endomorphisms of a pair, possibly moving the subobject. -/
structure Motion (S : Part B) where
  big : Hom (cylinder B) B
  small : Hom (cylinder S.obj) S.obj
  square : small.comp (incl S) = (cyl (incl S)).comp big

def Solved (a : Hom S.obj X) (b : Hom B Y) (f : Hom X Y) (g : Hom S.obj S.obj)
    (h : Hom B B) := ∃ z : Hom B X, (incl S).comp z = g.comp a ∧ z.comp f = h.comp b

theorem Motion.shift (m : Motion S) (d : FibreMap f)
    {a : Hom S.obj X} {b : Hom B Y} (sq : a.comp f = (incl S).comp b)
    {i : Fin 2} (j : Fin 2)
    (t : Solved a b f (evaluate m.small i) (evaluate m.big i)) :
    Solved a b f (evaluate m.small j) (evaluate m.big j) := by
  obtain ⟨z,p,q⟩ := t
  let y : Data B f i := ⟨z,m.big.comp b,q⟩
  have u : (y.pull (incl S)).Fits (m.small.comp a) :=
    ⟨p.symm,(congrArg (Hom.comp m.small) sq).trans
      (congrArg (fun g => Hom.comp g b) m.square)⟩
  obtain ⟨g,h,k⟩ := y.lift d (m.small.comp a) u
  exact ⟨evaluate g j,congrArg (fun v => evaluate v j) k,
    congrArg (fun v => evaluate v j) h.2⟩

/-- A contracting pair of paths supplies a lift for every cylinder fibration. -/
theorem contract (d : FibreMap f) (l r : Motion S) (p : Hom B S.obj)
    (a₁ : evaluate l.small 1 = (incl S).comp p) (a₂ : evaluate l.big 1 = p.comp (incl S))
    (b₁ : evaluate l.small 0 = evaluate r.small 0)
    (b₂ : evaluate l.big 0 = evaluate r.big 0)
    (e₁ : evaluate r.small 1 = Hom.id _) (e₂ : evaluate r.big 1 = Hom.id _) :
    Lift S f := by
  intro a b sq
  have t : Solved a b f (evaluate l.small 1) (evaluate l.big 1) := by
    rw [a₁,a₂]
    exact ⟨p.comp a,rfl,congrArg (Hom.comp p) sq⟩
  have s := l.shift d sq 0 t
  rw [b₁,b₂] at s
  have w := r.shift d sq 1 s
  rw [e₁,e₂] at w
  exact w

end
end WeakUnits.Rezk.Kan.Horns
