module
public import Geometry.PushoutPresheaves

@[expose] public section

/-! # Coproducts indexed by the generators in the functor category -/

namespace WeakUnits.Geometry.Sites
open CategoryTheory Opposite Limits
open scoped Simplicial
noncomputable section
open Theta Theta.Site

open Theta.NerveStep
namespace Repeated
variable {C : Theta.Cat} {I : Type} {F : Full C} {P Q : SetPre C}

abbrev summands (I : Type) (P : SetPre C) : I → Full C := fun _ => simplicial P.const

abbrev obj (I : Type) (P : SetPre C) := simplicial (copies I P).const

abbrev injection (i : I) (P : SetPre C) : simplicial P.const ⟶ obj I P :=
  transform (summand i P).const

def family (I : Type) (P : SetPre C) : Cofan (summands I P) :=
  Cofan.mk (obj I P) (fun i => injection i P)

theorem extend (v : I → (simplicial P.const ⟶ F)) :
    ∃ g : obj I P ⟶ F, (∀ i, injection i P ≫ g = v i) ∧
      ∀ h, (∀ i, injection i P ≫ h = v i) → h = g := by
  obtain ⟨t,p,u⟩ := NerveStep.coproduct P (T := read F) (fun i => readMap (v i))
  refine ⟨maps (obj I P) F t,fun i => read_injective ?_,fun h k => read_injective ?_⟩
  · rw [read_comp,read_maps (F := obj I P) (G := F) t]
    exact p i
  rw [read_maps (F := obj I P) (G := F) t]
  exact u (readMap h) (fun i => congrArg readMap (k i))

def isCoproduct (I : Type) (P : SetPre C) : IsColimit (family I P) :=
  Cofan.IsColimit.mk _ (fun t => (extend (P := P) t.inj).choose)
    (fun t => (extend (P := P) t.inj).choose_spec.1)
    (fun t => (extend (P := P) t.inj).choose_spec.2)

theorem ext {a b : obj I P ⟶ F} (h : ∀ i, injection i P ≫ a = injection i P ≫ b) : a = b :=
  Cofan.IsColimit.hom_ext (isCoproduct I P) _ _ h

def iso (I : Type) (P : SetPre C) : obj I P ≅ ∐ summands I P :=
  (isCoproduct I P).coconePointUniqueUpToIso (coproductIsCoproduct _)

theorem leg (i : I) (P : SetPre C) :
    injection i P ≫ (iso I P).hom = Sigma.ι (summands I P) i :=
  (isCoproduct I P).comp_coconePointUniqueUpToIso_hom (coproductIsCoproduct _) ⟨i⟩

theorem leg_inv (i : I) (P : SetPre C) :
    Sigma.ι (summands I P) i ≫ (iso I P).inv = injection i P := by
  rw [← leg,Category.assoc,Iso.hom_inv_id,Category.comp_id]

end Repeated
end
end WeakUnits.Geometry.Sites
