module
public import Geometry.QuasiHomotopyCategory
public import Mathlib.AlgebraicTopology.SimplicialSet.HoFunctorMonoidal

@[expose] public section

/-! # The walking isomorphism acts on homotopy categories by natural isomorphisms -/

namespace WeakUnits.Geometry.SimplicialHo
open CategoryTheory Opposite SSet MonoidalCategory
open scoped Simplicial
noncomputable section
universe u
variable {K L P : SSet.{u}}

/-- The 0-coskeleton of a pair of vertices. -/
def interval : SSet.{u} where
  obj a := ULift.{u} (Fin (a.unop.len + 1) → Fin 2)
  map d := ↾fun t => ⟨t.down ∘ d.unop.toOrderHom⟩
  map_id _ := by apply ConcreteCategory.hom_ext; intro; rfl
  map_comp _ _ := by apply ConcreteCategory.hom_ext; intro; rfl

def atBit (K : SSet.{u}) (i : Fin 2) : K ⟶ interval ⊗ K where
  app _ := ↾fun x => (⟨fun _ => i⟩,x)
  naturality _ _ _ := by apply ConcreteCategory.hom_ext; intro; rfl

abbrev bit (i : Fin 2) : interval.{u} _⦋0⦌ := ⟨fun _ => i⟩

def arc (i j : Fin 2) : interval.{u}.Edge (bit i) (bit j) :=
  Edge.mk ⟨fun a => if a.val = 0 then i else j⟩
    (by apply ULift.ext; funext k; fin_cases k; rfl)
    (by apply ULift.ext; funext k; fin_cases k; rfl)

def triangle (i j l : Fin 2) :
    Edge.CompStruct (arc.{u} i j) (arc j l) (arc i l) :=
  Edge.CompStruct.mk ⟨fun a => if a.val = 0 then i else if a.val = 1 then j else l⟩
    (by apply ULift.ext; funext k; fin_cases k <;> rfl)
    (by apply ULift.ext; funext k; fin_cases k <;> rfl)
    (by apply ULift.ext; funext k; fin_cases k <;> rfl)

def bitIso (i j : Fin 2) :
    HomotopyCategory.mk (X := interval.{u}) (bit i) ≅
      HomotopyCategory.mk (X := interval.{u}) (bit j) where
  hom := HomotopyCategory.homMk (arc i j)
  inv := HomotopyCategory.homMk (arc j i)
  hom_inv_id := by
    rw [HomotopyCategory.homMk_comp_homMk (triangle i j i)]
    have e : arc.{u} i i = Edge.id (bit i) := Edge.ext (ULift.ext (by funext a; fin_cases a <;> rfl))
    rw [e,HomotopyCategory.homMk_id]
  inv_hom_id := by
    rw [HomotopyCategory.homMk_comp_homMk (triangle j i j)]
    have e : arc.{u} j j = Edge.id (bit j) := Edge.ext (ULift.ext (by funext a; fin_cases a <;> rfl))
    rw [e,HomotopyCategory.homMk_id]

theorem map_comp (f : K ⟶ L) (g : L ⟶ P) :
    mapHomotopyCategory (f ≫ g) = mapHomotopyCategory f ⋙ mapHomotopyCategory g :=
  congrArg Cat.Hom.toFunctor (hoFunctor.map_comp f g)

theorem map_id (K : SSet.{u}) : mapHomotopyCategory (𝟙 K) = 𝟭 _ :=
  congrArg Cat.Hom.toFunctor (hoFunctor.map_id K)

end
end WeakUnits.Geometry.SimplicialHo
