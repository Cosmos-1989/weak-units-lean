module
public import Geometry.SpineUniversalLimit

@[expose] public section

/-! # The iterated pullback in the category of lower-dimensional models -/
namespace WeakUnits.Geometry.Multi.Iteration
open CategoryTheory Opposite
open scoped Simplicial CategoryTheory.Prod
open Tamsamani Tamsamani.Recursive Tamsamani.Recursive.Essential
noncomputable section
variable {n m : ℕ}
open Tamsamani.Transfer CategoryTheory.Limits
open ObjectProperty (homMk)
variable {A B : Rows (n+1)}
variable {C : Type 1} [Category.{0} C]
namespace Spine
variable {P : Rows n} (h : Inner A) (L : Strings (series A) m)

def nested (h : Inner A) : Nested n :=
  (admissible n).lift (series A) (fun m => h.each m.unop.len)

def forgetFork (h : Inner A) (L : Strings (nested h) m) : Strings (series A) m :=
  Multifork.ofι _ L.pt.obj (fun i => (L.ι i).hom) (fun j =>
    congrArg (fun f => f.hom) (L.condition j))

def modelFork (h : Inner A) (m : ℕ) : Strings (nested h) m :=
  Multifork.ofι _
    (⟨stringRow A m,admissible_zero ((tuples_iff _).mpr (h.strings m))⟩ : Models n)
    (fun i => homMk ((fork A m).ι i)) (fun j =>
      ObjectProperty.hom_ext _ ((fork A m).condition j))

/-- The iterated pullback exists inside the preceding Tamsamani
category. The mediating natural transformation already lies in
that category since it is a full subcategory. -/
def modelLimit (h : Inner A) (m : ℕ) : IsLimit (modelFork h m) :=
  Multifork.IsLimit.mk _ (fun S => homMk (universal h (forgetFork h S)))
    (fun S i => ObjectProperty.hom_ext _ (universal_fac h (forgetFork h S) i))
    (fun S u v => ObjectProperty.hom_ext _ (universal_unique h (forgetFork h S) u.hom
      (fun i => congrArg (fun f => f.hom) (v i))))

theorem model_canonical (h : Inner A) (m : ℕ) :
    ((modelLimit h m).lift (cone (nested h) m)).hom = h.comparison m := by
  symm
  apply universal_unique h (forgetFork h (cone (nested h) m))
  rintro (j|j)
  · exact factor (m := m) h (Sum.inl j)
  exact factor (m := m) h (Sum.inr j)

end Spine
end
end WeakUnits.Geometry.Multi.Iteration
