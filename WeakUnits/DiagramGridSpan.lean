module
public import WeakUnits.SmallDiagramTests
public import WeakUnits.NerveComparison

@[expose] public section

/-! # Vertical comparisons for products of small preorders -/
namespace WeakUnits.Theta.Indexed
open Site Ordinary Cells Cells.Native.FourNerve
open Rewriting.Construction.Tower.Replacement
open Positive Positive.PureSite
open Pasting (KanObject HEquiv)
noncomputable section


variable {C : Relative.{1,0}}
namespace SmallTests
open CutMaps (Thin)
open Rezk (Grid Table Spans Transformation WeakLaws NaturalChain)
open Rezk.NerveTest (postcompose)
variable {J K : Thin}

def rectangle (J K : Thin) : Category.{0,0} where
  Obj := J.Obj × K.Obj
  Hom a b := PLift (J.le a.1 b.1 ∧ K.le a.2 b.2)
  one _ := ⟨J.refl _,K.refl _⟩
  mul f g := ⟨J.trans f.down.1 g.down.1,K.trans f.down.2 g.down.2⟩
  left _ := rfl
  right _ := rfl
  assoc _ _ _ := rfl

def tabulate (A : Table C J K) : Ordinary.Fun (rectangle J K) C.toCategory where
  obj x := A.atPos x.1 x.2
  map f := A.act f.down.1 f.down.2
  one _ := A.unit _ _
  mul _ _ := (A.law _ _ _ _).symm

def grid (A : Ordinary.Fun (rectangle J K) C.toCategory) : Table C J K where
  atPos i j := A.obj (i,j)
  act f g := A.map ⟨f,g⟩
  unit _ _ := A.one _
  law _ _ _ _ := (A.mul _ _).symm

def tableMap {A B : Ordinary.Fun (rectangle J K) C.toCategory} (v : WeakChange (C := C) A B) :
    Transformation (grid A) (grid B) where
  atPos a b := v.val (a,b)
  weak _ _ := v.weak _
  natural h k := v.natural ⟨h,k⟩

theorem spans (J K : Thin) : Spans realizationFunctor sectionFunctor J K := by
  intro X
  obtain ⟨M,⟨l⟩,⟨r⟩⟩ := ModelDiagram.realized_span (tabulate X.val)
  exact ⟨grid M,⟨tableMap l⟩,⟨tableMap r⟩⟩

theorem tests (J : Thin) (k : Nat) :
    Function.Injective (postcompose realizationFunctor withHoms_laws weak_laws J k) ∧
    Function.Surjective (postcompose realizationFunctor withHoms_laws weak_laws J k) :=
  Rezk.NerveTest.test_equivalence _ _ _ _ (spans _ _) section_chain

open Tamsamani (pcMap)
open Rezk (nerveMap level)

theorem components (k : Nat) :
    Function.Injective (pcMap (nerveMap realizationFunctor) (level k)) ∧
    Function.Surjective (pcMap (nerveMap realizationFunctor) (level k)) :=
  Rezk.components_bijective _ _ withHoms_laws weak_laws (spans _ _) section_chain

end SmallTests

end
end WeakUnits.Theta.Indexed
