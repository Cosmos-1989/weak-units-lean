module
public import Geometry.ReversedHorns

@[expose] public section

/-! # Reversing an invertible edge and an invertible transformation -/
namespace WeakUnits.Geometry.Joyal.Reversal
open CategoryTheory Opposite SSet MonoidalCategory
open scoped Simplicial
noncomputable section
universe u
open SimplicialHo (Related atBit interval)
variable {X Y Z T : SSet.{u}} {n : ℕ}
open SimplicialHo (arc)
def mirror : interval.{u} ⟶ interval.op where
  app _ := ↾fun a => ⟨fun i => a.down i.rev⟩
  naturality a b f := by
    apply ConcreteCategory.hom_ext
    intro x
    apply ULift.ext
    funext i
    change x.down (f.unop.toOrderHom i.rev) =
      x.down (f.unop.toOrderHom i.rev).rev.rev
    rw [Fin.rev_rev]

theorem mirror_arc : mirror.{u}.app (op ⦋1⦌) (arc 1 0).edge =
    (opObjEquiv (X := interval)).symm (arc 0 1).edge := by
  apply ULift.ext
  funext i
  fin_cases i <;> rfl

theorem reverse_edge [X.Quasicategory] {e : X _⦋1⦌} (h : IsoEdge (X := X) e) :
    IsoEdge (X := X.op) (opObjEquiv.symm e) := by
  obtain ⟨t,k⟩ := Joyal.extend (Joyal.edgeOf (X := X) e) h
  have d := (iso_arc.{u} 1 0).map (mirror ≫ opFunctor.map t)
  rw [NatTrans.comp_app,ConcreteCategory.comp_apply,mirror_arc] at d
  change t.app _ (arc 0 1).edge = e at k
  rw [← k]
  exact d

theorem restore_edge [X.Quasicategory] {e : X.op _⦋1⦌} (h : IsoEdge (X := X.op) e) :
    IsoEdge (X := X) (opObjEquiv e) := by
  let _ := opposite_quasi X
  exact (reverse_edge h).map (opFunctorCompOpFunctorIso.hom.app X)

def parameter (X : SSet.{u}) : interval ⊗ X.op ⟶ (interval ⊗ X).op :=
  mirror ▷ X.op

theorem reversed {f g : X ⟶ Y} (h : Related f g) :
    Related (opFunctor.map f) (opFunctor.map g) := by
  obtain ⟨t,rfl,rfl⟩ := h
  exact ⟨parameter X ≫ opFunctor.map t,rfl,rfl⟩

theorem turned {f g : X.op ⟶ Y} (h : Related f g) :
    Related (turn f) (turn g) :=
  related_pre (reversed h) (opFunctorCompOpFunctorIso.inv.app X)

theorem restored {f g : X ⟶ Y.op} (h : Related f g) :
    Related (back f) (back g) :=
  related_post (reversed h) (opFunctorCompOpFunctorIso.hom.app Y)

end
end WeakUnits.Geometry.Joyal.Reversal
