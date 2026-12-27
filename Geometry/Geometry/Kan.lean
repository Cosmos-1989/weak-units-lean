module
public import Geometry.Horns

@[expose] public section

/-! # Kan fibrancy supplies the vertical extension test -/

namespace WeakUnits.Geometry
open CategoryTheory Opposite
open scoped Simplicial

noncomputable section

open MonoidalCategory SSet Limits HomotopicalAlgebra SSet.modelCategoryQuillen
open Pasting PathObject Track

variable {X : Pasting.Simp} {K : SSet.{0}} {n : ℕ} {U : Pasting.Sub X} {i : Fin 2}

def wall (U : Pasting.Sub X) (i : Fin 2) := (line U).union (endAt (full X) i)
def side (U : Pasting.Sub X) (i : Fin 2) := (subcomplex U).unionProd Λ[1, i]

theorem on_side (z : (diagram X ⊗ Δ[1]) _⦋n⦌) :
    z ∈ (side U i).obj (op ⦋n⦌) ↔
      (wall U i).has (z.1,operator (stdSimplex.objEquiv z.2)) := by
  rw [side,Subcomplex.mem_unionProd_iff,end_iff]
  exact ⟨fun h => h.elim (fun e => .inr ⟨trivial,e⟩) Or.inl,
    fun h => h.elim Or.inr (fun e => .inl e.2)⟩

def boundaryMap (p : PartialMap (wall U i) (fromSet K)) : (side U i : SSet) ⟶ K where
  app _ := ↾fun z => p.val (z.val.1,operator (stdSimplex.objEquiv z.val.2))
    ((on_side _).mp z.property)
  naturality a b f := by
    ext z
    have e := p.natural (operator f.unop) _ ((on_side _).mp z.property)
    change _ = K.map (simplexHom (operator f.unop)).op _ at e
    rw [simplexHom_operator,Quiver.Hom.op_unop] at e
    exact e

def readPrism (d : diagram X ⊗ Δ[1] ⟶ K) : PartialMap (line (full X)) (fromSet K) where
  val {m} z _ := d.app (op ⦋m⦌) (z.1,stdSimplex.objEquiv.symm (simplexHom z.2))
  natural {m n} u z _ := by
    let a : (diagram X ⊗ Δ[1]) _⦋n⦌ := (z.1,stdSimplex.objEquiv.symm (simplexHom z.2))
    exact ConcreteCategory.congr_hom (d.naturality (simplexHom u).op) a

theorem extendWall [KanComplex K] (p : PartialMap (wall U i) (fromSet K)) :
    ∃ d : PartialMap (line (full X)) (fromSet K),
      ∀ {m} (z : (slab X).obj m) (h : (wall U i).has z), d.val z trivial = p.val z h := by
  obtain ⟨d,e⟩ := lift_end (subcomplex U) i (boundaryMap p)
  refine ⟨readPrism d,?_⟩
  intro m z h
  let a : (diagram X ⊗ Δ[1]) _⦋m⦌ := (z.1,stdSimplex.objEquiv.symm (simplexHom z.2))
  have t : a ∈ (side U i).obj (op ⦋m⦌) := (on_side a).mpr h
  have v := ConcreteCategory.congr_hom (NatTrans.congr_app e (op ⦋m⦌)) ⟨a,t⟩
  refine v.trans ?_
  exact p.val_eq _ h (Prod.ext rfl (operator_simplexHom z.2))

/-- Every Kan complex of Mathlib satisfies the cylinder tests, also
in arbitrary small simplicial degrees and with either endpoint. -/
theorem kan_fromSet (K : SSet.{0}) [KanComplex K] : KanObject (fromSet K) := by
  apply (PathObject.test _).mpr
  intro i n a b h
  have g : a.EqualOn (edge b i) := by
    rintro m ⟨x,t⟩ l ⟨_,w⟩
    change t = Cylinder.const i m at w
    subst t
    exact val_eq h x l
  obtain ⟨r,z⟩ := extendWall (U := Skeleta.boundary n) (i := i) (a.glue (edge b i) g)
  exact ⟨r,PartialMap.ext fun x l => (z x (.inl l)).trans (a.first _ g x l),
    PartialMap.ext fun x l => (z (x,Cylinder.const i _) (.inr ⟨l,rfl⟩)).trans
      (a.second _ g _ ⟨l,rfl⟩)⟩

end
end WeakUnits.Geometry
