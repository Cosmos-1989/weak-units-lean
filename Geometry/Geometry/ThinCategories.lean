module
public import Geometry.Subdivisions
public import Mathlib.CategoryTheory.IsoCat
public import Mathlib.AlgebraicTopology.SimplicialSet.Nerve
public import Mathlib.CategoryTheory.Grothendieck
public import WeakUnits.PartitionTheorems

@[expose] public section

/-! # Mathlib categories of flags and labelled subdivisions -/

namespace WeakUnits.Geometry.Subdivision
open CategoryTheory Opposite
open scoped Simplicial
open WeakUnits.CutMaps (Thin)
noncomputable section
variable {I J L : Thin} {m n k : ℕ}

def Obj (I : Thin) := I.Obj

instance (I : Thin) : Preorder (Obj I) where
  le := I.le
  le_refl := I.refl
  le_trans _ _ _ := I.trans

def functor (f : CutMaps.Map I J) : Obj I ⥤ Obj J where
  obj := f.app
  map u := homOfLE (f.mono (leOfHom u))

theorem functor_ext {C : Type} [SmallCategory C] {F G : C ⥤ Obj I}
    (h : ∀ X, F.obj X = G.obj X) : F = G :=
  CategoryTheory.Functor.ext h fun _ _ _ => Subsingleton.elim _ _

def iso (e : CutMaps.OrderIso I J) : IsoCat (Obj I) (Obj J) where
  functor := functor e.forward
  inverse := functor e.backward
  unit_eq := functor_ext fun x => (e.left x).symm
  counit_eq := functor_ext fun x => e.right x

open CutMaps.Nerve (Simplex)
open WeakUnits.Join.Nerves (simp)

def correspondence (I : Thin) (n : ℕ) : Simplex I n ≃ ComposableArrows (Obj I) n where
  toFun s :=
    { obj := s.app
      map := fun f => homOfLE (s.mono (leOfHom f)) }
  invFun f := ⟨f.obj,fun e => leOfHom (f.map (homOfLE e))⟩
  left_inv _ := rfl
  right_inv _ := functor_ext fun _ => rfl

def nerveIso (I : Thin) : diagram (simp I) ≅ CategoryTheory.nerve (Obj I) :=
  NatIso.ofComponents (fun a => (correspondence I a.unop.len).toIso) (by
    intro a b d
    apply ConcreteCategory.hom_ext
    intro x
    exact functor_ext fun _ => rfl)

theorem nerve_natural (f : CutMaps.Map I J) :
    arrow (WeakUnits.Join.Nerves.map f) ≫ (nerveIso J).hom =
      (nerveIso I).hom ≫ CategoryTheory.nerveMap (functor f) := by
  apply NatTrans.ext
  funext i
  apply ConcreteCategory.hom_ext
  intro x
  exact functor_ext fun _ => rfl

abbrev classifying (C : Type) [SmallCategory C] := SSet.toTop.obj (CategoryTheory.nerve C)

def homeomorphism (I : Thin) : realization I ≃ₜ classifying (Obj I) :=
  TopCat.homeoOfIso (SSet.toTop.mapIso (nerveIso I))

def nerveOfIso {C D : Type} [SmallCategory C] [SmallCategory D]
    (e : IsoCat C D) : CategoryTheory.nerve C ≅ CategoryTheory.nerve D where
  hom := CategoryTheory.nerveMap e.functor
  inv := CategoryTheory.nerveMap e.inverse
  hom_inv_id := congrArg CategoryTheory.nerveMap e.unit_eq.symm
  inv_hom_id := congrArg CategoryTheory.nerveMap e.counit_eq

def classifyingIso {C D : Type} [SmallCategory C] [SmallCategory D]
    (e : IsoCat C D) : classifying C ≃ₜ classifying D :=
  TopCat.homeoOfIso (SSet.toTop.mapIso (nerveOfIso e))

end
end WeakUnits.Geometry.Subdivision
