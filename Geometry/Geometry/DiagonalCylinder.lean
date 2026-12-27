module
public import Geometry.DiagonalAdjunction
public import Geometry.ProductIsomorphisms

@[expose] public section

/-! # The marked diagonal turns vertical cylinders into invertible diagram edges -/

namespace WeakUnits.Geometry.Rectangular
open CategoryTheory Opposite Tamsamani
open scoped Simplicial
noncomputable section
universe u v
open Rezk.Kan hiding cut
open Tamsamani.Transfer (Part)
open Large (simplex delta encode decode)
open Joyal (IsoEdge isoEdge_id)
open Joyal.Alternating (cut cut_id cut_comp cut_map)
open MonoidalCategory MonoidalClosed
variable {m n k l r : ℕ}

variable {A B C : Space.{u} 1} {X Y Z : SSet.{max 1 u}}

open Tamsamani.Transfer (cylinder)
open Joyal.Prism (endAt Good)

def cylinderDiag (A : Space.{u} 1) : Δ[1] ⊗ diag A ≅ diag (cylinder A) where
  hom := {
    app _ := ↾fun x => ⟨(decode x.1,x.2.down)⟩
    naturality _ _ _ := rfl }
  inv := {
    app _ := ↾fun x => (encode x.down.1,ULift.up x.down.2)
    naturality _ _ _ := by apply ConcreteCategory.hom_ext; intro; rfl }
  hom_inv_id := by
    apply SSet.hom_ext
    intro k
    apply ConcreteCategory.hom_ext
    intro x
    exact Prod.ext (Large.encode_decode x.1) rfl
  inv_hom_id := rfl

def cylinderMap (g : Hom A B) : Hom (cylinder A) (cylinder B) :=
  ⟨fun x => (x.1,g.app x.2),fun d t x => Prod.ext rfl (g.nat d t x.2)⟩

def time (f : Hom (cylinder A) (nerve X)) : Δ[1] ⊗ diag A ⟶ X :=
  (cylinderDiag A).hom ≫ read f

theorem time_at (f : Hom (cylinder A) (nerve X)) (j : Fin 2) :
    endAt _ j ≫ time f = read ((atEnd j A).comp f) := rfl

theorem time_pre (f : Hom (cylinder A) (nerve X)) (g : Hom B A) :
    Δ[1] ◁ onDiag g ≫ time f = time ((cylinderMap g).comp f) := rfl

theorem time_good (f : Hom (cylinder A) (nerve X)) : Good (time f) := by
  intro z
  let x := A.res (hor (Delta.ident 0)) (Delta.drop 1) z.down
  have h := read_respects f (Delta.ident 1,x)
  have e : A.res (hor (Delta.drop 1)) (Delta.ident 1) x =
      A.res (hor (Delta.drop 1)) (Delta.drop 1) z.down :=
    A.comp _ (hor (Delta.ident 0)) _ _ z.down
  unfold vertical at h
  change IsoEdge (X := X) ((read f).app _ (ULift.up
    (Delta.ident 1,A.res (hor (Delta.drop 1)) (Delta.ident 1) x))) at h
  have s : delta (SimplexCategory.σ (0 : Fin 1)) = Delta.drop 1 :=
    Delta.ext fun _ => Subsingleton.elim (α := Fin 1) _ _
  erw [e] at h
  change IsoEdge (X := X) ((read f).app _ (ULift.up
    (Delta.ident 1,A.res (hor (delta (SimplexCategory.σ (0 : Fin 1))))
      (delta (SimplexCategory.σ (0 : Fin 1))) z.down)))
  erw [s]
  exact h

theorem time_inj {f g : Hom (cylinder A) (nerve X)} (e : time f = time g) : f = g :=
  read_injective ((cancel_epi (cylinderDiag A).hom).mp e)

theorem realize_time [X.Quasicategory] (f : Δ[1] ⊗ diag A ⟶ X) (h : Good f)
    (j : Fin 2) (d : Respects (endAt _ j ≫ f)) :
    ∃ a : Hom (cylinder A) (nerve X), time a = f := by
  have k : Respects ((cylinderDiag A).inv ≫ f) := by
    rintro ⟨b,z⟩
    exact Joyal.good_mixed h j (vertical z) (d z) b
  exact ⟨write _ k,by rw [time,read_write,Iso.hom_inv_id_assoc]⟩

end
end WeakUnits.Geometry.Rectangular
