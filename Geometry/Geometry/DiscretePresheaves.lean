module
public import Geometry.RealizedDiagrams
public import Geometry.DiscreteRealization

@[expose] public section

/-! # The natural map from a realized presheaf to its discrete component presheaf -/

namespace WeakUnits.Geometry
open CategoryTheory Opposite
open scoped Simplicial

noncomputable section

open Theta Theta.Site

namespace Sites
variable {C D : Theta.Cat} {X Y Z : Pre C}

open ComponentsOfSpace

def discrete (A : Type) : TopCat := @TopCat.of A ⊥

instance (A : Type) : DiscreteTopology (discrete A) := ⟨rfl⟩

def lift {A B : Type} (f : A → B) : discrete A ⟶ discrete B :=
  TopCat.ofHom (X := discrete A) (Y := discrete B) ⟨fun a => f a, continuous_of_discreteTopology⟩

variable {M N : SetPre C}

def constant (M : SetPre C) : (Shape C)ᵒᵖ ⥤ TopCat.{0} where
  obj i := discrete (M.obj i.unop)
  map f := lift (M.res f.unop)
  map_id _ := ConcreteCategory.hom_ext _ _ fun t => M.ident t
  map_comp f g := ConcreteCategory.hom_ext _ _ fun t => (M.comp g.unop f.unop t).symm

def onSets (a : NatMap M N) : constant M ⟶ constant N where
  app i := lift (@a.app i.unop)
  naturality _ _ f := ConcreteCategory.hom_ext _ _ fun t => a.natural f.unop t

def quotient (X : Pre C) : topological X ⟶ constant X.pi where
  app i := TopCat.ofHom (X := space (X.obj i.unop)) (Y := labels (X.obj i.unop)) (label (X.obj i.unop))
  naturality _ _ f := ConcreteCategory.hom_ext _ _ fun x =>
    natural (X.act f.unop) (.mk x)

theorem quotient_natural (a : Transform X Y) :
    map a ≫ quotient Y = quotient X ≫ onSets a.pi := by
  ext i : 2
  exact ConcreteCategory.hom_ext _ _ fun x => natural (a.val i.unop) (.mk x)

theorem reduce (X : Pre C) (t : ∀ x, Pasting.Truncated (X.obj x)) (i : (Shape C)ᵒᵖ) :
    Fibrewise.Universal ((quotient X).app i).hom :=
  projection (t i.unop)

/-- Objectwise realization of constant simplicial diagrams. -/
def collapse (M : SetPre C) : topological M.const ≅ constant M :=
  NatIso.ofComponents (fun i => TopCat.isoOfHomeo (discreteHomeo (discrete (M.obj i.unop)))) (by
    intro i j f
    apply ConcreteCategory.hom_ext
    intro x
    obtain ⟨n,s,p,rfl⟩ := simplex_surjective (X := M.const.obj i.unop) x
    change discreteHomeo (discrete (M.obj j.unop))
      (realize (M.const.act f.unop) (atSimplex _ s p)) =
      M.res f.unop (discreteHomeo (discrete (M.obj i.unop)) (atSimplex _ s p))
    rw [atSimplex_map]
    exact (discrete_apply (discrete (M.obj j.unop)) (M.res f.unop s) p).trans
      (congrArg (M.res f.unop) (discrete_apply (discrete (M.obj i.unop)) s p).symm))

theorem quotient_is_realized (X : Pre C) :
    map X.toPi ≫ (collapse X.pi).hom = quotient X := by
  ext i : 2
  exact ConcreteCategory.hom_ext _ _ fun x => quotient_value (X := X.obj i.unop) x

end Sites

end
end WeakUnits.Geometry
