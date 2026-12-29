module
public import Geometry.ArbitraryBinaryPushout

@[expose] public section

/-! # The lower skeleton and the two images of the input globes -/

namespace WeakUnits.Geometry.Sites
open CategoryTheory Limits Opposite
open scoped Simplicial
noncomputable section
open Theta Theta.Positive
namespace Gluing
variable {C : Theta.Cat} {W : Wide C}

open Theta.Collapse PureSite
variable {n : ℕ}

variable {i : Fin n} {X Y : Pos (arrows n)} {a b : summit n ⟶ X}

def lower (X : Pos (arrows n)) : Subfunctor (CategoryTheory.yoneda.obj X) where
  obj y := { _f | (Theta.height n).low y.unop.val }
  map f _ k := low_pre (x := some _) (y := some _) f.unop k (fun e => nomatch e)

def region (a b : summit n ⟶ X) : Subfunctor (CategoryTheory.yoneda.obj X) :=
  lower X ⊔ (Subfunctor.range (CategoryTheory.yoneda.map a) ⊔
    Subfunctor.range (CategoryTheory.yoneda.map b))

theorem region_iff (a b : summit n ⟶ X) (f : Y ⟶ X) :
    f ∈ (region a b).obj (op Y) ↔
      (Theta.height n).low Y.val ∨ (∃ u : Y ⟶ summit n, u ≫ a = f) ∨
        (∃ u : Y ⟶ summit n, u ≫ b = f) :=
  Iff.rfl

theorem on_inputs (i : Fin n) (j : Fin 2) :
    port i j ∈ (domain (Inert.shape i)).obj (op (summit n)) :=
  (membership _).mpr (.inl ((PureSite.system n).coreAt (Binary.port i j).property
    (peak_globe n)))

theorem only_inputs {f : Y ⟶ Inert.shape i}
    (h : f ∈ (domain (Inert.shape i)).obj (op Y)) (k : ¬ (Theta.height n).low Y.val) :
    ∃ j : Fin 2, ∃ u : Y ⟶ summit n, u ≫ port i j = f := by
  obtain ⟨e,t⟩ := (inputs (Binary.real i) (a := some Y) f k).mp h
  have a : Y = summit n := Option.some.inj e
  subst Y
  obtain ⟨j,r⟩ := Binary.onto i ⟨f,t⟩
  exact ⟨j,𝟙 _,(Category.id_comp _).trans (congrArg Subtype.val r)⟩

end Gluing
end
end WeakUnits.Geometry.Sites
