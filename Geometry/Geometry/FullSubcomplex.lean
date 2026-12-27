module
public import Geometry.PrismAssembly
public import Geometry.FunctorQuasicategories

@[expose] public section

/-! # Full simplicial subcomplexes cut out by predicates on vertices -/

namespace WeakUnits.Geometry.Joyal
open CategoryTheory Opposite SSet Limits
open scoped Simplicial
noncomputable section
universe u
variable {X Y Z W : SSet.{u}} {m n : ℕ} {p : X ⟶ Y} {i : Fin (n + 2)}

open MonoidalCategory MonoidalClosed
variable {P : X _⦋0⦌ → Prop}

def full {X : SSet.{u}} (P : X _⦋0⦌ → Prop) : X.Subcomplex where
  obj a := { x | ∀ f : a ⟶ op ⦋0⦌, P (X.map f x) }
  map {a b} f x h := by
    intro g
    exact (congrArg P (ConcreteCategory.congr_hom (X.map_comp f g) x)).mp (h (f ≫ g))

theorem full_at (x : (full P : SSet) _⦋0⦌) : P x.val := by
  have e : X.map (𝟙 _) x.val = x.val := by rw [X.map_id]; rfl
  exact (congrArg P e).mp (x.property (𝟙 _))

def fullLift (f : Y ⟶ X) (h : ∀ x, P (f.app _ x)) : Y ⟶ (full P : SSet) where
  app _ := ↾fun y => ⟨f.app _ y,fun t =>
    (congrArg P (ConcreteCategory.congr_hom (f.naturality t) y)).mp (h _)⟩
  naturality a b g := by
    apply ConcreteCategory.hom_ext
    intro y
    have t := ConcreteCategory.congr_hom (f.naturality g) y
    exact Subtype.ext t

theorem fullLift_ι (f : Y ⟶ X) (h : ∀ x, P (f.app _ x)) :
    fullLift (P := P) f h ≫ (full P).ι = f := rfl

theorem full_inner (P : X _⦋0⦌ → Prop) : InnerFibration (full P).ι := by
  constructor
  rintro _ _ _ ⟨i,l,r⟩
  constructor
  intro f g sq
  have h : ∀ x, P (g.app _ x) := by
    intro x
    let z : (Λ[_,i] : SSet.{u}) _⦋0⦌ := ⟨x, by rw [horn_obj_zero]; trivial⟩
    have e := ConcreteCategory.congr_hom (NatTrans.congr_app sq.w _) z
    exact (congrArg P e).mp (full_at (f.app _ z))
  refine ⟨⟨fullLift (P := P) g h,?_,rfl⟩⟩
  rw [← cancel_mono (full P).ι, Category.assoc, fullLift_ι]
  exact sq.w.symm

theorem full_quasi [X.Quasicategory] (P : X _⦋0⦌ → Prop) :
    Quasicategory (full P : SSet) := by
  let _ := full_inner P
  exact quasicategory_of_innerFibration (full P).ι

end
end WeakUnits.Geometry.Joyal
