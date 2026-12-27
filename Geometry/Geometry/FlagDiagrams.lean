module
public import Geometry.OverActualBases

@[expose] public section

/-! # Chains of proper nonempty ideals as a strict diagram of categories -/

namespace WeakUnits.Geometry.Subdivision
open CategoryTheory Opposite
open scoped Simplicial
open WeakUnits.CutMaps (Thin)
noncomputable section
variable {I J L : Thin} {m n k : ℕ}

open WeakUnits.Cutting (Ranked)
open WeakUnits.Cutting.Partitions (push push_id push_comp fibre total read)
open WeakUnits.Join (Listed Slots)
variable {E : Type} {B : Thin} (S : Slots E B) (R : E → E → Prop) (h : Listed E)

def inCat {C D : Type} [SmallCategory C] [SmallCategory D] (e : IsoCat C D) :
    Cat.of C ≅ Cat.of D where
  hom := e.functor.toCatHom
  inv := e.inverse.toCatHom
  hom_inv_id := congrArg (fun f : C ⥤ C => f.toCatHom) e.unit_eq.symm
  inv_hom_id := congrArg (fun f : D ⥤ D => f.toCatHom) e.counit_eq

/-- The fibre over each base is the product of the chains of proper
nonempty ideals of the individual slots. An empty slot has just the
empty chain. -/
def flagFamily : Obj B ⥤ Cat.{0,0} where
  obj b := Cat.of (Obj (S.fibre R b))
  map f := (functor ((S.diagram R).up (leOfHom f))).toCatHom
  map_id b := congrArg (fun F : Obj (S.fibre R b) ⥤ Obj (S.fibre R b) => F.toCatHom)
    (functor_ext (F := functor ((S.diagram R).up (B.refl b))) (G := 𝟭 _)
      ((S.diagram R).unit b))
  map_comp {b _ d} f g := congrArg (fun F : Obj (S.fibre R b) ⥤ Obj (S.fibre R d) => F.toCatHom)
    (functor_ext (F := functor ((S.diagram R).up (leOfHom (f ≫ g))))
      (G := functor ((S.diagram R).up (leOfHom f)) ⋙ functor ((S.diagram R).up (leOfHom g)))
      fun p => ((S.diagram R).mul _ _ p).symm)

def recordCuts : family S R h ≅ flagFamily S R :=
  NatIso.ofComponents (fun b => inCat (iso (read S R h b))) (by
    intro b c f
    exact congrArg (fun F : Obj (fibre S R b) ⥤ Obj (S.fibre R c) => F.toCatHom)
      (functor_ext (F := functor (push S R h (leOfHom f)) ⋙ (iso (read S R h c)).functor)
        (G := (iso (read S R h b)).functor ⋙ functor ((S.diagram R).up (leOfHom f)))
        (Cutting.Partitions.push_cuts S R h (leOfHom f))))

def liftIso {A : Type} [SmallCategory A] {F G : A ⥤ Cat.{0,0}} (e : F ≅ G) :
    IsoCat (Grothendieck F) (Grothendieck G) where
  functor := Grothendieck.map e.hom
  inverse := Grothendieck.map e.inv
  unit_eq := by
    rw [← Grothendieck.map_comp_eq,e.hom_inv_id,Grothendieck.map_id_eq]
  counit_eq := by
    rw [← Grothendieck.map_comp_eq,e.inv_hom_id,Grothendieck.map_id_eq]

def flagIso : IsoCat (Assembly S R h) (Grothendieck (flagFamily S R)) :=
  liftIso (recordCuts S R h)

theorem flag_projection : (flagIso S R h).functor ⋙ Grothendieck.forget (flagFamily S R) =
    Grothendieck.forget (family S R h) := rfl

end
end WeakUnits.Geometry.Subdivision
