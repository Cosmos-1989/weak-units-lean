module
public import Geometry.AdjoiningColimit
public import WeakUnits.StrictBoundaryObjects

@[expose] public section

/-! # The strict boundaries are iterated pushouts beginning with the initial object -/
namespace WeakUnits.Geometry.Unital.Boundaries
open CategoryTheory Limits
open Theta Theta.Site StrictTower
noncomputable section
variable {V : StrictTower.Cartesian} {n : ℕ} {P : Tests V n}
    {u v z w : (theta n).Obj}
    (h : P.ForFaces u v) (R : P.Shell z) (D : P.Ball z) (S : P.Shell w)
    (d : GlobeFaces (Support.thetaSystem n) z w)

abbrev globe (P : Tests V n) (w : (theta n).Obj) : Base V := ⟨P.shape w⟩
abbrev rim (S : P.Shell w) : Base V := ⟨S.obj⟩
abbrev inc : rim R ⟶ globe P z := R.into h D
abbrev side (e : Bool) : globe P z ⟶ rim S := S.face d e

theorem joint {T : Base V} {f g : rim S ⟶ T}
    (p : side S d false ≫ f = side S d false ≫ g)
    (q : side S d true ≫ f = side S d true ≫ g) (a : P.ForFaces u v) : f = g :=
  S.unique a d fun e => by cases e <;> assumption

theorem square :
    IsPushout (inc h R D) (inc h R D) (side S d false) (side S d true) := by
  apply IsPushout.mk'
  · apply (R.agreeing h D (S.face d)).mpr
    intro x a k
    have e := S.parallel d (V.one S.obj) a k
    simp only [V.right] at e
    exact e
  · exact fun _ _ _ f g => joint S d f g h
  intro T f g t
  let p : Bool → V.Hom (P.shape z) T.val := fun b => if b then g else f
  obtain ⟨q,r,_⟩ := S.glue h d p ((R.agreeing h D p).mp t)
  exact ⟨q,r false,r true⟩

open StrictTower.Computad StrictTower.Computad.Boundaries Rewriting.Computad

def start : IsInitial (rim shell₀) :=
  IsInitial.ofUniqueHom (fun T => (vertices T.val).choose)
    (fun T => (vertices T.val).choose_spec)

theorem first :
    IsPushout (inc first_tests shell₀ ball₀) (inc first_tests shell₀ ball₀)
      (side shell₁ faces₁ false) (side shell₁ faces₁ true) :=
  square _ _ _ _ _

theorem second :
    IsPushout (inc first_tests shell₁ ball₁) (inc first_tests shell₁ ball₁)
      (side shell₂ faces₂ false) (side shell₂ faces₂ true) :=
  square _ _ _ _ _

theorem third :
    IsPushout (inc first_tests shell₂ ball₂) (inc first_tests shell₂ ball₂)
      (side shell₃ faces₃ false) (side shell₃ faces₃ true) :=
  square _ _ _ _ _

end
end WeakUnits.Geometry.Unital.Boundaries
