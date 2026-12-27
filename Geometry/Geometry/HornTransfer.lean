module
public import Geometry.LiftComparison
public import WeakUnits.VerticalHornLift

@[expose] public section

/-! # The relative cylinder test implies all Mathlib horn lifts -/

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

def encode (x : Delta k n) : (Δ[n] : SSet.{u}) _⦋k⦌ :=
  stdSimplex.objEquiv.symm (simplex x)

def decode (x : (Δ[n] : SSet.{u}) _⦋k⦌) : Delta k n :=
  delta (stdSimplex.objEquiv x)

theorem encode_decode (x : (Δ[n] : SSet.{u}) _⦋k⦌) : encode (decode x) = x :=
  stdSimplex.ext _ _ (fun _ => rfl)

theorem in_horn (x : (Δ[n] : SSet.{u}) _⦋k⦌) :
    x ∈ Λ[n,i].obj (op ⦋k⦌) ↔ (Horns.horn i).has (p := ()) (decode x) := by
  rw [mem_horn_iff_notMem_range]
  exact ⟨fun ⟨j,c,h⟩ => ⟨j,c,fun b w => h ⟨b,w⟩⟩,
    fun ⟨j,c,h⟩ => ⟨j,c,fun ⟨b,w⟩ => h b w⟩⟩

def readHorn (a : (Λ[n,i] : SSet) ⟶ nerve X) : Tamsamani.Hom (Horns.horn i).obj X where
  app {_ k} x := a.app (op ⦋k⦌) ⟨encode x.val,(in_horn _).mpr x.property⟩
  nat {_ _ _ l} _ t x := ConcreteCategory.congr_hom (a.naturality (simplex t).op)
    (⟨encode x.val,(in_horn _).mpr x.property⟩ : (Λ[n,i] : SSet.{u}) _⦋l⦌)

def readSimplex (a : Δ[n] ⟶ nerve X) : Tamsamani.Hom (Horns.simplex n) X where
  app {_ k} x := a.app (op ⦋k⦌) (encode x)
  nat _ t x := ConcreteCategory.congr_hom (a.naturality (simplex t).op) (encode x)

def writeSimplex (a : Tamsamani.Hom (Horns.simplex n) X) : Δ[n] ⟶ nerve X where
  app k := ↾fun x => a.app (p := ()) (decode x)
  naturality _ _ t := by
    apply ConcreteCategory.hom_ext
    intro x
    exact a.nat (p := ()) (q := ()) () (delta t.unop) (decode x)

theorem lifts_horn (d : FibreMap f) (j : Fin (n+2)) :
    HasLiftingProperty Λ[n+1,j].ι (induced f) := by
  constructor
  intro a b sq
  have e : (readHorn a).comp f = (incl (Horns.horn j)).comp (readSimplex b) := by
    apply Tamsamani.Hom.ext
    intro p k x
    exact ConcreteCategory.congr_hom (NatTrans.congr_app sq.w (op ⦋k⦌))
      (⟨encode x.val,(in_horn _).mpr x.property⟩ : (Λ[n+1,j] : SSet.{u}) _⦋k⦌)
  obtain ⟨g,l,r⟩ := Horns.lifting d j _ _ e
  refine ⟨⟨writeSimplex g,?_,?_⟩⟩
  · apply SSet.hom_ext
    intro k
    apply ConcreteCategory.hom_ext
    intro x
    exact (app_eq (n := 0) (p := ()) (k := k.unop.len) l
      ⟨decode x.val,(in_horn _).mp x.property⟩).trans
        (congrArg (a.app k) (Subtype.ext (encode_decode x.val)))
  apply SSet.hom_ext
  intro k
  apply ConcreteCategory.hom_ext
  intro x
  exact (app_eq (n := 0) (p := ()) (k := k.unop.len) r (decode x)).trans
    (congrArg (b.app k) (encode_decode x))

theorem fibre (d : FibreMap f) : HomotopicalAlgebra.Fibration (induced f) := by
  rw [SSet.modelCategoryQuillen.fibration_iff]
  intro _ _ _ h
  simp only [J,MorphismProperty.iSup_iff] at h
  obtain ⟨n,⟨j⟩⟩ := h
  exact lifts_horn d j

end Large
end
end WeakUnits.Geometry
