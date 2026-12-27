module
public import WeakUnits.VerticalResolution

@[expose] public section

/-! # Relative simplicial homotopy classes with an arbitrary fixed boundary -/
namespace WeakUnits.Rezk.Kan
open Tamsamani Transfer
noncomputable section
open Classical
universe u v w z
variable {n m k l : Nat} {p q r : Shape n}
variable {B : Space.{u} n} {A : Part B} {X Y Z : Space.{1} n} {x : Hom A.obj X}

/-- Maps with specified values on every simplex of the subspace. -/
def Ext (A : Part B) {X : Space.{1} n} (x : Hom A.obj X) :=
  {a : Hom B X // (incl A).comp a = x}

namespace Ext

structure Edge (a b : Ext A x) where
  hom : Hom (cylinder B) X
  left : evaluate hom 0 = a.val
  right : evaluate hom 1 = b.val
  fixed : (cyl (incl A)).comp hom = (forget A.obj).comp x

inductive Rel : Ext A x → Ext A x → Prop where
  | step {a b} : Edge a b → Rel a b
  | refl (a) : Rel a a
  | symm {a b} : Rel a b → Rel b a
  | trans {a b c} : Rel a b → Rel b c → Rel a c

variable {a b c : Ext A x}

def map (f : Hom X Y) (a : Ext A x) : Ext A (x.comp f) :=
  ⟨a.val.comp f,congrArg (fun m => Hom.comp m f) a.property⟩

theorem Rel.map (f : Hom X Y) (h : Rel a b) : Rel (Ext.map f a) (Ext.map f b) := by
  induction h with
  | step e =>
    exact .step ⟨e.hom.comp f,congrArg (fun m => Hom.comp m f) e.left,
      congrArg (fun m => Hom.comp m f) e.right,congrArg (fun m => Hom.comp m f) e.fixed⟩
  | refl => exact .refl _
  | symm _ t => exact t.symm
  | trans _ _ t r => exact t.trans r

def paths (A : Part B) (x : Hom A.obj X) : Setoid (Ext A x) :=
  ⟨Rel,⟨Rel.refl,Rel.symm,Rel.trans⟩⟩

def classes (A : Part B) (x : Hom A.obj X) := Quotient (paths A x)

def induced (A : Part B) (x : Hom A.obj X) (f : Hom X Y) :
    classes A x → classes A (x.comp f) :=
  Quotient.lift (fun a => Quotient.mk _ (map f a)) (fun _ _ e => Quotient.sound (Rel.map f e))

def Bijective (A : Part B) (x : Hom A.obj X) (f : Hom X Y) :=
  Function.Injective (induced A x f) ∧ Function.Surjective (induced A x f)

theorem compose {f : Hom X Y} {g : Hom Y Z} (a : Bijective A x f)
    (b : Bijective A (x.comp f) g) : Bijective A x (f.comp g) := by
  have e : induced A x (f.comp g) = (induced A (x.comp f) g) ∘ (induced A x f) :=
    funext fun q => Quotient.inductionOn q (fun _ => rfl)
  unfold Bijective
  rw [e]
  exact ⟨b.1.comp a.1,b.2.comp a.2⟩

end Ext

end
end WeakUnits.Rezk.Kan
