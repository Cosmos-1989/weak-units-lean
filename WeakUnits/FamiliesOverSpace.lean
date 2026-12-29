module
public import WeakUnits.FibrewiseDiagonal
public import WeakUnits.LocalizedInverses

@[expose] public section

/-! # Kan families and cartesian diagrams over a fixed simplicial set -/
namespace WeakUnits.Theta.Bisimplex
open Site Pasting
noncomputable section
namespace Total
variable {a b c k l m n : Nat} {X Y Z : Pre delta} {A B E K L S : Simp}

open Ordinary (Relative RelFun)

structure Bundle (S : Simp) where
  space : Simp
  map : Map space S
  kan : KanFibration map

structure Diagram (S : Simp) where
  space : Pre delta
  map : Transform space (base S)
  fibrant : Injective map
  cartesian : Cartesian map

abbrev Bundle.Hom (M N : Bundle S) :=
  {f : Map M.space N.space // f.thenMap N.map = M.map}

abbrev Diagram.Hom (M N : Diagram S) :=
  {f : Transform M.space N.space // f.thenMap N.map = M.map}

def Bundle.comp {M N R : Bundle S} (f : M.Hom N) (g : N.Hom R) : M.Hom R :=
  ⟨f.val.thenMap g.val,(congrArg f.val.thenMap g.property).trans f.property⟩

def Diagram.comp {M N R : Diagram S} (f : M.Hom N) (g : N.Hom R) : M.Hom R :=
  ⟨f.val.thenMap g.val,(congrArg f.val.thenMap g.property).trans f.property⟩

def fibreArrow {M N : Bundle S} (f : M.Hom N) (x : S.obj 0) :=
  onFibre (p := M.map) (r := N.map) f.val (identity S) f.property x

def bundles (S : Simp) : Relative.{1,0} where
  Obj := Bundle S
  Hom := Bundle.Hom
  one M := ⟨identity M.space,rfl⟩
  mul := Bundle.comp
  left _ := rfl
  right _ := rfl
  assoc _ _ _ := rfl
  weak f := ∀ x, HEquiv (fibreArrow f x)

def diagrams (S : Simp) : Relative.{1,0} where
  Obj := Diagram S
  Hom := Diagram.Hom
  one M := ⟨Transform.id M.space,rfl⟩
  mul := Diagram.comp
  left _ := rfl
  right _ := rfl
  assoc _ _ _ := rfl
  weak f := ∀ n, HEquiv (f.val.val n)

theorem bundle_laws (S : Simp) : Rezk.WeakLaws (bundles S) where
  compose u v x := (u x).comp (v x)
  cancel v w x := HEquiv.cancel_right (v x) (w x)

theorem diagram_laws (S : Simp) : Rezk.WeakLaws (diagrams S) where
  compose u v x := (u x).comp (v x)
  cancel v w x := HEquiv.cancel_right (v x) (w x)

theorem bundle_ids (S : Simp) : Rezk.Kan.MG.Ids (bundles S) :=
  fun _ _ => ⟨identity _,.refl _,.refl _⟩

theorem diagram_ids (S : Simp) : Rezk.Kan.MG.Ids (diagrams S) :=
  fun _ _ => ⟨identity _,.refl _,.refl _⟩

end Total
end
end WeakUnits.Theta.Bisimplex
