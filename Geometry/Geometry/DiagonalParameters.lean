module
public import Geometry.DiagonalLifting

@[expose] public section

/-! # Vertical parameter spaces and their partial families on the marked diagonal -/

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

variable {A B C : Space.{0} 1} {X Y Z : SSet.{1}} {p : X ⟶ Y}
open Rezk.Kan.CSS (row spine walking origin)
open Rezk.Kan.MG.Inner (horn)

variable {T L : Space.{0} 0} {U : Part T}
open Rezk.Kan.MG.Universal (Param tensorMap Extension)
open Large (lifted)

def paramIso (A : Space.{0} 1) (T : Space.{0} 0) :
    diag A ⊗ lifted T ≅ diag (Param A T) where
  hom := {
    app _ := ↾fun x => ⟨(x.1.down,x.2.down)⟩
    naturality _ _ _ := rfl }
  inv := {
    app _ := ↾fun x => (ULift.up x.down.1,ULift.up x.down.2)
    naturality _ _ _ := rfl }
  hom_inv_id := rfl
  inv_hom_id := rfl

def part (U : Part T) : lifted U.obj ⟶ lifted T :=
  onDiag (incl (Rezk.Kan.side 1 U))

instance (U : Part T) : CategoryTheory.Mono (part U) :=
  (inferInstance : CategoryTheory.Mono (onDiag (incl (Rezk.Kan.side 1 U))))

def family (f : Hom (Param A T) (nerve X)) : diag A ⊗ lifted T ⟶ X :=
  (paramIso A T).hom ≫ read f

theorem family_inj {f g : Hom (Param A T) (nerve X)} (e : family f = family g) : f = g :=
  read_injective ((cancel_epi (paramIso A T).hom).mp e)

def Vertical (f : diag A ⊗ lifted T ⟶ X) := ∀ z : A.pt (0,()) 1,
  ∀ y : (lifted T) _⦋1⦌, IsoEdge (X := X) (f.app _ (vertical z,y))

theorem family_vertical (f : Hom (Param A T) (nerve X)) : Vertical (family f) := by
  intro z y
  have e := read_respects f (z,y.down)
  change IsoEdge (X := X) ((read f).app _ (ULift.up
    (A.res (hor (Delta.drop 1)) (Delta.ident 1) z,T.res () (Delta.ident 1) y.down))) at e
  erw [T.ident y.down] at e
  exact e

theorem realize_family (f : diag A ⊗ lifted T ⟶ X) (h : Vertical f) :
    ∃ t : Hom (Param A T) (nerve X), family t = f := by
  have e : Respects ((paramIso A T).inv ≫ f) := by
    rintro ⟨z,y⟩
    exact h z ⟨T.res () (Delta.ident 1) y⟩
  exact ⟨write _ e,by rw [family,read_write,Iso.hom_inv_id_assoc]⟩

theorem family_source (i : Hom A B) (f : Hom (Param B T) (nerve X)) :
    family ((tensorMap i T).comp f) = onDiag i ▷ lifted T ≫ family f := rfl

theorem family_param (U : Part T) (f : Hom (Param A T) (nerve X)) :
    family ((MG.Universal.face A U).comp f) = diag A ◁ part U ≫ family f := rfl

def VerticalExtension (i : Hom A B) (X : SSet.{1}) :=
  ∀ {T : Space.{0} 0} (U : Part T) (a : diag B ⊗ lifted U.obj ⟶ X)
    (b : diag A ⊗ lifted T ⟶ X),
    onDiag i ▷ lifted U.obj ≫ a = diag A ◁ part U ≫ b → Vertical a → Vertical b →
    ∃ f : diag B ⊗ lifted T ⟶ X, diag B ◁ part U ≫ f = a ∧
      onDiag i ▷ lifted T ≫ f = b ∧ Vertical f

theorem extension {i : Hom A B} (h : VerticalExtension i X) : Extension i (nerve X) := by
  intro T U a b e
  obtain ⟨f,l,r,v⟩ := h U (family a) (family b) (congrArg family e)
    (family_vertical a) (family_vertical b)
  obtain ⟨t,rfl⟩ := realize_family f v
  exact ⟨t,family_inj l,family_inj r⟩

end
end WeakUnits.Geometry.Rectangular
