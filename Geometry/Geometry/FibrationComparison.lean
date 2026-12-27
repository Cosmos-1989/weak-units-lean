module
public import Geometry.HornTransfer

@[expose] public section

/-! # Equivalence of the Mathlib and relative cylinder fibration criteria -/

namespace WeakUnits.Geometry
open CategoryTheory Opposite
open scoped Simplicial

noncomputable section

namespace Large
open SSet SSet.modelCategoryQuillen
open Tamsamani Tamsamani.Transfer Rezk.Kan
universe u
variable {X Y : Space.{u} 0} {f : Tamsamani.Hom X Y} {K L : SSet.{u}}

variable {m n k l : ℕ} {i : Fin (n+1)}

open MonoidalCategory HomotopicalAlgebra
variable {W : Space.{0} 0} {P Q : Space.{1} 0} {p : Tamsamani.Hom P Q}

def onCylinder (b : Tamsamani.Hom (cylinder W) P) : lifted W ⊗ Δ[1] ⟶ nerve P where
  app _ := ↾fun z => b.app (p := ()) (decode z.2,z.1.down)
  naturality _ _ d := by
    apply ConcreteCategory.hom_ext
    intro z
    exact b.nat (p := ()) (q := ()) () (delta d.unop) (decode z.2,z.1.down)

theorem of_fibration (h : Fibration (induced p)) : FibreMap p := by
  rintro _ ⟨W,A,j,rfl⟩ a b e
  have l : HasLiftingProperty (box A j).ι (induced p) :=
    (anodyneExtensions_unionProd_ι (face A) _ (anodyneExtensions.horn_ι j))
      _ (mem_fibrations (induced p))
  have s : CommSq (into (K := nerve P) a) (box A j).ι (induced p) (onCylinder b) := by
    constructor
    apply SSet.hom_ext
    intro k
    apply ConcreteCategory.hom_ext
    intro z
    exact app_eq (n := 0) (p := ()) (k := k.unop.len) e
      ⟨(decode z.val.2,z.val.1.down),(member _).mp z.property⟩
  refine ⟨out s.lift,Tamsamani.Hom.ext ?_,Tamsamani.Hom.ext ?_⟩
  · intro q n z
    let t : (lifted W ⊗ Δ[1]) _⦋n⦌ := (ULift.up z.val.2,encode z.val.1)
    have m : t ∈ (box A j).obj (op ⦋n⦌) := (member t).mpr z.property
    exact ConcreteCategory.congr_hom (NatTrans.congr_app s.fac_left (op ⦋n⦌)) ⟨t,m⟩
  intro q n z
  let t : (lifted W ⊗ Δ[1]) _⦋n⦌ := (ULift.up z.2,encode z.1)
  exact ConcreteCategory.congr_hom (NatTrans.congr_app s.fac_right (op ⦋n⦌)) t

theorem fibre_iff : FibreMap p ↔ Fibration (induced p) :=
  ⟨fibre,of_fibration⟩

theorem kan (h : Rezk.Kan.Fibrant P) : KanComplex (nerve P) := by
  refine (isFibrant_iff _).2 ⟨?_⟩
  rw [fibrations_eq]
  intro _ _ _ t
  simp only [J,MorphismProperty.iSup_iff] at t
  obtain ⟨n,⟨j⟩⟩ := t
  have : HasLiftingProperty Λ[n+1,j].ι (induced (endMap P)) := lifts_horn h j
  refine ⟨fun {a _} _ => ?_⟩
  let b : Δ[n+1] ⟶ nerve (Rezk.Kan.terminal 0) :=
    { app := fun _ => ↾fun _ => PUnit.unit, naturality := fun _ _ _ => rfl }
  have sq : CommSq a Λ[n+1,j].ι (induced (endMap P)) b := ⟨rfl⟩
  exact ⟨⟨sq.lift,sq.fac_left,by subsingleton⟩⟩

theorem kan_iff : Rezk.Kan.Fibrant P ↔ KanComplex (nerve P) :=
  ⟨kan,fun h => @fibrant (nerve P) h⟩

end Large
end
end WeakUnits.Geometry
