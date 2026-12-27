module
public import Geometry.LargeDiagrams
public import Geometry.SingularKan

@[expose] public section

/-! # Small cylinder tests on singular simplicial sets of large spaces -/

namespace WeakUnits.Geometry
open CategoryTheory Opposite
open scoped Simplicial

noncomputable section

open SSet
open scoped BigOperators

namespace Large
open Tamsamani Tamsamani.Transfer Rezk Rezk.Kan
open MonoidalCategory
universe u
variable {m n : ℕ} {X Y Z : Space.{u} 0}

variable {W : Space.{0} 0} {A : Part W} {i : Fin 2} {K : SSet.{1}}

def lifted (W : Space.{0} 0) : SSet.{1} where
  obj a := ULift.{1} (W.pt () a.unop.len)
  map d := ↾fun x => ULift.up (W.res () (delta d.unop) x.down)
  map_id _ := by ext x; exact W.ident x.down
  map_comp f g := by
    ext x
    exact (W.comp () () (delta g.unop) (delta f.unop) x.down).symm

def face (A : Part W) : (lifted W).Subcomplex where
  obj _ := {x | A.has x.down}
  map a _ h := A.stable () (delta a.unop) h

def box (A : Part W) (i : Fin 2) := (face A).unionProd Λ[1, i]

theorem member (z : (lifted W ⊗ Δ[1]) _⦋n⦌) :
    z ∈ (box A i).obj (op ⦋n⦌) ↔
      (tube A i).has (p := ()) (delta (stdSimplex.objEquiv z.2),z.1.down) := by
  rw [box,Subcomplex.mem_unionProd_iff,end_iff]
  have eq : operator (stdSimplex.objEquiv z.2) = Pasting.Cylinder.const i n ↔
      delta (stdSimplex.objEquiv z.2) = atTime i n := by
    constructor
    · intro h
      exact Delta.ext fun j => Fin.ext (congrArg (fun f =>
        Pasting.Arrow.atV f j.val (Nat.le_of_lt_succ j.isLt)) h)
    intro h
    apply Pasting.Arrow.ext
    intro j hj
    exact congrArg (fun f => Fin.val (Delta.app f ⟨j,Nat.lt_succ_of_le hj⟩)) h
  rw [eq]
  exact or_comm

def into (a : Tamsamani.Hom (tube A i).obj (large K)) : (box A i : SSet) ⟶ K where
  app _ := ↾fun z => a.app ⟨(delta (stdSimplex.objEquiv z.val.2),z.val.1.down),
    (member _).mp z.property⟩
  naturality m n d := by
    ext z
    have h := a.nat (p := ()) () (delta d.unop)
      ⟨(delta (stdSimplex.objEquiv z.val.2),z.val.1.down),(member _).mp z.property⟩
    change _ = K.map (simplex (delta d.unop)).op _ at h
    rw [simplex_delta,Quiver.Hom.op_unop] at h
    exact h

def out (d : lifted W ⊗ Δ[1] ⟶ K) : Tamsamani.Hom (cylinder W) (large K) where
  app {p n} x := d.app (op ⦋n⦌) (ULift.up x.2,stdSimplex.objEquiv.symm (simplex x.1))
  nat {p q m n} _ a x := by
    let t : (lifted W ⊗ Δ[1]) _⦋n⦌ := (ULift.up x.2,stdSimplex.objEquiv.symm (simplex x.1))
    exact ConcreteCategory.congr_hom (d.naturality (simplex a).op) t

theorem fibrant (K : SSet.{1}) [KanComplex K] : Rezk.Kan.Fibrant (large K) := by
  rintro _ ⟨W,A,i,rfl⟩ a b _
  obtain ⟨d,e⟩ := lift_end (face A) i (into a)
  refine ⟨out d,Tamsamani.Hom.ext ?_,Tamsamani.Hom.ext fun _ => rfl⟩
  intro p n z
  let t : (lifted W ⊗ Δ[1]) _⦋n⦌ := (ULift.up z.val.2,stdSimplex.objEquiv.symm (simplex z.val.1))
  have m : t ∈ (box A i).obj (op ⦋n⦌) := (member t).mpr z.property
  exact ConcreteCategory.congr_hom (NatTrans.congr_app e (op ⦋n⦌)) ⟨t,m⟩

abbrev singular (B : TopCat.{1}) := large (TopCat.toSSet.obj B)

theorem singular_fibrant (B : TopCat.{1}) : Rezk.Kan.Fibrant (singular B) :=
  @fibrant (TopCat.toSSet.obj B) (HornGeometry.singularKan B)

end Large

end
end WeakUnits.Geometry
