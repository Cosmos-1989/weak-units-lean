module
public import Geometry.FunctorTests
public import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.Inner.PushoutProduct

@[expose] public section

/-! # The quasicategories of simplicial functors and their restriction maps -/

namespace WeakUnits.Geometry.SimplicialHo
open CategoryTheory Opposite SSet MonoidalCategory
open scoped Simplicial
noncomputable section
universe u
variable {K L P : SSet.{u}}

open MonoidalClosed
variable {f g : K ⟶ L} {s : L ⟶ K}

abbrev diagrams (K L : SSet.{u}) := (ihom K).obj L

theorem diagrams_quasi (K L : SSet.{u}) [L.Quasicategory] :
    (diagrams K L).Quasicategory := inferInstance

theorem restrict_inner (i : K ⟶ L) [Mono i] (P : SSet.{u}) [P.Quasicategory] :
    InnerFibration ((pre i).app P) := inferInstance

structure Pair (f : K ⟶ L) (s : L ⟶ K) : Prop extends Inverses f s where
  source : K.Quasicategory
  target : L.Quasicategory

theorem Pair.swap (e : Pair f s) : Pair s f :=
  ⟨⟨e.counit,e.unit⟩,e.target,e.source⟩

theorem Inverses.restrict (e : Inverses f s) (P : SSet.{u}) [P.Quasicategory] :
    Pair ((pre f).app P) ((pre s).app P) :=
  ⟨e.before P, inferInstance, inferInstance⟩

theorem Pair.maps (e : Pair f s) (P : SSet.{u}) :
    Pair ((ihom P).map f) ((ihom P).map s) :=
  ⟨e.toInverses.after P, @diagrams_quasi P K e.source, @diagrams_quasi P L e.target⟩

/-- A map is an object of the homotopy category of its simplicial functor category. -/
def objectOfMap (K L : SSet.{u}) : (K ⟶ L) ≃ (diagrams K L).HomotopyCategory :=
  curryHomEquiv'.trans ((SSet.unitHomEquiv _).trans HomotopyCategory.objEquiv.symm)

abbrev named (f : K ⟶ L) := objectOfMap K L f

theorem named_pre (f : K ⟶ L) (g : L ⟶ P) :
    (mapHomotopyCategory ((pre f).app P)).obj (named g) = named (f ≫ g) := by
  have h : curry' g ≫ (pre f).app P = curry' (f ≫ g) := by
    unfold curry'
    rw [curry_pre_app, ← Category.assoc, rightUnitor_naturality, Category.assoc]
  exact congrArg (fun t => HomotopyCategory.mk (SSet.unitHomEquiv (diagrams K P) t)) h

theorem named_post (f : K ⟶ L) (g : L ⟶ P) :
    (mapHomotopyCategory ((ihom K).map g)).obj (named f) = named (f ≫ g) :=
  congrArg (fun t => HomotopyCategory.mk (SSet.unitHomEquiv (diagrams K P) t))
    (curry'_ihom_map f g)

end
end WeakUnits.Geometry.SimplicialHo
