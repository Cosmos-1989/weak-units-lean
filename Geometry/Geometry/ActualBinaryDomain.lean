module
public import Geometry.ActualSiteParameters
public import Mathlib.CategoryTheory.Subfunctor.Basic

@[expose] public section

/-! # The prescribed union as a subfunctor of the Mathlib Yoneda presheaf -/

namespace WeakUnits.Geometry.Sites
open CategoryTheory Opposite
open scoped Simplicial
noncomputable section
open Theta Theta.Site Theta.Positive
namespace Inert
variable {C : Theta.Cat} {W : Wide C} {d : ℕ}
open Pasting (KanObject HEquiv)
open PureSite
variable {x : Pos W} {A : Part (yo (C := Augmented.cat W) (some x))}

abbrev face (A : Part (yo (C := Augmented.cat W) (some x))) :
    Subfunctor (CategoryTheory.yoneda.obj x) where
  obj y := {f | A.has (x := some y.unop) f}
  map f _ h := A.stable (x := some _) (y := some _) f.unop h

abbrev shape (i : Fin d) : Pos (PureSite.arrows d) :=
  ⟨Binary.shape d i,Binary.isPure d i⟩

abbrev regionAt (i : Fin d) : Subfunctor (CategoryTheory.yoneda.obj (shape i)) :=
  face (Concrete.domain i)

abbrev core (i : Fin d) : Subfunctor (CategoryTheory.yoneda.obj (shape i)) :=
  face ((PureSite.system d).core (Binary.pos i))

theorem mem {i : Fin d} {x : Pos (PureSite.arrows d)} (f : x ⟶ shape i) :
    f ∈ (regionAt i).obj (op x) ↔ f ∈ (core i).obj (op x) ∨ low d (some x) :=
  Concrete.parts (x := some x) (i := i) f

theorem proper (i : Fin d) :
    regionAt i = face ((PureSite.system d).proper (Binary.pos i)) :=
  congrArg (face (x := shape i)) (Binary.proper i).symm

end Inert
end
end WeakUnits.Geometry.Sites
