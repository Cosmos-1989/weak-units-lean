module
public import Geometry.HorizontalInversion
public import Geometry.CategoricalCriterion

@[expose] public section

/-! # The weak edges of a complete Segal space are exactly the horizontal isomorphisms -/

namespace WeakUnits.Geometry.Bisimplicial
open CategoryTheory Opposite Tamsamani
open scoped Simplicial
noncomputable section
open Rezk.Kan.MG (Object endsOf)
open Rezk.Kan
namespace Underlying
variable {m n k : ℕ} {X Y Z : Space.{1} 1}
open Large (simplex delta)
open Large (encode decode)
open Rezk.Kan.CSS (row)
open MG.Inner (horn)
variable {i : Fin (n+1)} {K L : SSet.{1}} {A B : Diagram.{1}}

open SimplicialHo (interval arc bitIso)
open SSet.HomotopyCategory (homMk)

def fromHorizontal (t : interval ⟶ Ho.horizontal X) : Tamsamani.Hom CSS.walking X where
  app {p k} x := X.res (Op.ident p) (Delta.drop k) (t.app (op ⦋p.1⦌) ⟨x⟩)
  nat := by
    intro p q k l b s x
    let z : X.pt q 0 := t.app (op ⦋q.1⦌) ⟨x⟩
    have h : t.app (op ⦋p.1⦌) ⟨x ∘ b.1.app⟩ = X.res b (Delta.ident 0) z :=
      ConcreteCategory.congr_hom (t.naturality (simplex b.1).op) ⟨x⟩
    change X.res (Op.ident p) (Delta.drop k) (t.app (op ⦋p.1⦌) ⟨x ∘ b.1.app⟩) =
      X.res b s (X.res (Op.ident q) (Delta.drop l) z)
    rw [h]
    refine (X.comp (Op.ident p) b (Delta.drop k) (Delta.ident 0) z).trans ?_
    refine Eq.trans ?_ (X.comp b (Op.ident q) s (Delta.drop l) z).symm
    rw [Op.id_comp,Op.comp_id]
    rfl

theorem recovers (t : interval ⟶ Ho.horizontal X) :
    (fromHorizontal t).app (p := (1,())) (k := 0) id = t.app _ (arc 0 1).edge := by
  have k : (arc.{1} 0 1).edge = ⟨id⟩ := by
    apply ULift.ext
    funext j
    fin_cases j <;> rfl
  rw [k]
  change X.res (Op.ident (MG.key 1)) (Delta.drop 0) _ = _
  rw [show Delta.drop 0 = Delta.ident 0 from (Delta.to_zero _).symm]
  exact X.ident _

theorem weak_iff (d : CSS.Complete X) {x y : (Ho.horizontal X) _⦋0⦌}
    (e : (Ho.horizontal X).Edge x y) :
    MG.Weak X e.edge ↔ IsIso (homMk e) := by
  refine ⟨weak_iso d e, fun k => ?_⟩
  let _ := underlying d
  obtain ⟨t,h⟩ := Joyal.extend e k
  exact (MG.Universal.coherent_iff d).mp ⟨fromHorizontal t,(recovers t).trans h⟩

theorem weak_edge_iff (d : CSS.Complete X) (v : X.pt MG.edge 0) :
    MG.Weak X v ↔ Joyal.IsoEdge (X := Ho.horizontal X) v :=
  weak_iff d (Joyal.edgeOf (X := Ho.horizontal X) v)

end Underlying
end
end WeakUnits.Geometry.Bisimplicial
