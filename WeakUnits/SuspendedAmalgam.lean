module
public import WeakUnits.WreathAmalgam

@[expose] public section

/-! # Suspension of an amalgam over a nonempty common shape -/

namespace WeakUnits.Theta.Positive
open Site Strings Collapse.Wreath Rect
open Pasting (Arrow)
noncomputable section

namespace Joining
variable {C : Cat} {W : Wide C} {o x y z : C.Obj}
    {l r : C.hom o x} {p q : C.hom x y} {X Y : Shape C}

theorem raised_glue (a : Amalgam W l r p q) (f g : Hom (susp x) Y)
    (e : mul (up l) f = mul (up r) g) :
    ∃ b : Hom (susp y) Y, mul (up p) b = f ∧ mul (up q) b = g ∧
      (W.step.has f → W.step.has g → W.step.has b) := by
  have u := congrArg Hom.outer e
  have v : f.outer = g.outer := u
  have c (i : Fin 1) (j : Fin Y.len) (t : Cross f.outer i j) : Cross g.outer i j :=
    v ▸ t
  have d (i : Fin 1) (j : Fin Y.len) (t : Cross f.outer i j) :=
    a.glued _ _ (match_up e i j t (c i j t))
  let b : Hom (susp y) Y := ⟨f.outer,fun i j t => Classical.choose (d i j t)⟩
  refine ⟨b,Hom.ext rfl ?_,Hom.ext v ?_,?_⟩
  · intro i j h k
    exact (read_up p b i j k).trans (Classical.choose_spec (d i j k)).1
  · intro i j h k
    exact (read_up q b i j h).trans (Classical.choose_spec (d i j h)).2.1
  intro s t
  exact ⟨s.1,fun i j h => (Classical.choose_spec (d i j h)).2.2 (s.2 i j h)
    (t.2 i j (c i j h))⟩

theorem suspended (a : Amalgam W l r p q) :
    Amalgam W.step (up l) (up r) (up p) (up q) where
  comm := (up_mul l p).trans ((congrArg up a.comm).trans (up_mul r q).symm)
  glued := raised_glue a
  ext := susp_ext a

end Joining
end
end WeakUnits.Theta.Positive
