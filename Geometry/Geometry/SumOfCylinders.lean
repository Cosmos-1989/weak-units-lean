module
public import Geometry.IntervalsOfSums

@[expose] public section

/-! # A cylinder for each index, including arbitrary mixtures of dimensions -/

namespace WeakUnits.Geometry.Sites
open CategoryTheory Opposite Limits
open scoped Simplicial
noncomputable section
open Theta Theta.Site

open Pasting.Cylinder (const)
namespace Cylinders
variable {C : Theta.Cat} {X Y T : Pre C} {B : Collapses C} (A : Marks B X)

namespace Cylinder

variable {I : Type} {F G : I → Full C} {H : Full C}
    (f : ∀ i, F i ⟶ G i) {g : ∐ F ⟶ ∐ G}
    (p : ∀ i, Sigma.ι F i ≫ g = f i ≫ Sigma.ι G i)

def family : Cofan (fun i => obj (f i)) :=
  Cofan.mk (obj g) (inclusionsOf f p)

def amalgamate (u : ∀ i, obj (f i) ⟶ H) : obj g ⟶ H :=
  (square g).desc (onParts f u) (onCaps f u) (junction f p u)

theorem branch (u : ∀ i, obj (f i) ⟶ H) (i : I) :
    inclusionsOf f p i ≫ amalgamate f p u = u i := by
  apply (square (f i)).hom_ext
  · unfold inclusionsOf amalgamate
    rw [← Category.assoc,map_side,Category.assoc,(square g).inl_desc]
    exact interval_fac _ _
  unfold inclusionsOf amalgamate
  rw [← Category.assoc,map_cap,Category.assoc,(square g).inr_desc]
  exact Sigma.ι_comp_desc _ _

theorem ext {u v : obj g ⟶ H}
    (h : ∀ i, inclusionsOf f p i ≫ u = inclusionsOf f p i ≫ v) : u = v := by
  apply (square g).hom_ext
  · apply interval_ext
    intro i
    rw [← Category.assoc,← Category.assoc,← map_side (p i),Category.assoc,Category.assoc]
    exact congrArg (fun t => side (f i) ≫ t) (h i)
  apply Sigma.hom_ext
  intro i
  rw [← Category.assoc,← Category.assoc,← map_cap (p i),Category.assoc,Category.assoc]
  exact congrArg (fun t => cap (f i) ≫ t) (h i)

def sum : IsColimit (family f p) :=
  Cofan.IsColimit.mk _ (fun t => amalgamate f p t.inj) (fun t => branch f p t.inj)
    (fun t _ k => ext f p fun i => (k i).trans (branch f p t.inj i).symm)

def iso : ∐ (fun i => obj (f i)) ≅ obj g :=
  (coproductIsCoproduct _).coconePointUniqueUpToIso (sum f p)

theorem leg (i : I) :
    Sigma.ι (fun i => obj (f i)) i ≫ (iso f p).hom = inclusionsOf f p i :=
  (coproductIsCoproduct _).comp_coconePointUniqueUpToIso_hom (sum f p) ⟨i⟩

def bases : ∐ F ⟶ ∐ (fun i => obj (f i)) :=
  Limits.Sigma.map (fun i => base (f i))

theorem base_eq : bases f ≫ (iso f p).hom = base g := by
  apply Sigma.hom_ext
  intro i
  unfold bases
  rw [← Category.assoc,Sigma.ι_map,Category.assoc,leg]
  exact map_base (p i)

theorem bases_mono : CategoryTheory.Mono (bases f) := by
  let g' := Limits.Sigma.map f
  let p' : ∀ i, Sigma.ι F i ≫ g' = f i ≫ Sigma.ι G i := fun _ => Sigma.ι_map _ _
  have := mono g'
  rw [show bases f = base g' ≫ (iso f p').inv by
    rw [← base_eq f p',Category.assoc,Iso.hom_inv_id,Category.comp_id]]
  infer_instance

end Cylinder
end Cylinders
end
end WeakUnits.Geometry.Sites
