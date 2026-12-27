module
public import Geometry.RestrictionIsofibration

@[expose] public section

/-! # Isomorphisms on the diagonals of squares in simplicial sets -/

namespace WeakUnits.Geometry.Joyal
open CategoryTheory Opposite SSet Limits
open scoped Simplicial
noncomputable section
universe u
variable {X Y Z W : SSet.{u}} {m n : ℕ} {p : X ⟶ Y} {i : Fin (n + 2)}

open MonoidalCategory MonoidalClosed
variable {P : X _⦋0⦌ → Prop}

open SimplicialHo

open SSet.HomotopyCategory (homMk)
open Joyal.Prism (atPoint endAt Good)

open SSet.HomotopyCategory (homMk_comp_homMk)

def across {a b : X _⦋0⦌} {x y : Y _⦋0⦌} (e : X.Edge a b) (d : Y.Edge x y) :
    (X ⊗ Y).Edge (a,x) (b,y) :=
  Edge.ofTruncated (e.toTruncated.tensor d.toTruncated)

theorem mixed (f : X ⊗ Y ⟶ Z) {a b : X _⦋0⦌} {x y : Y _⦋0⦌}
    (e : X.Edge a b) (d : Y.Edge x y)
    (l : IsoEdge (X := Z) (f.app _ (e.edge,Y.σ 0 x)))
    (r : IsoEdge (X := Z) (f.app _ (X.σ 0 b,d.edge))) :
    IsoEdge (X := Z) (f.app _ (e.edge,d.edge)) := by
  have h : (across e (.id x)).CompStruct (across (.id b) d) (across e d) :=
    Edge.CompStruct.ofTruncated ((Truncated.Edge.CompStruct.compId e.toTruncated).tensor
      (Truncated.Edge.CompStruct.idComp d.toTruncated))
  have := (isIso_iff ((across e (.id x)).map f)).mpr l
  have := (isIso_iff ((across (.id b) d).map f)).mpr r
  apply (isIso_iff ((across e d).map f)).mp
  rw [← homMk_comp_homMk (h.map f)]
  infer_instance

theorem mixed_edge (f : X ⊗ Y ⟶ Z) (e : X _⦋1⦌) (d : Y _⦋1⦌)
    (l : ∀ x, IsoEdge (X := Z) (f.app _ (e,Y.σ 0 x)))
    (r : ∀ b, IsoEdge (X := Z) (f.app _ (X.σ 0 b,d))) :
    IsoEdge (X := Z) (f.app _ (e,d)) :=
  mixed f (edgeOf (X := X) e) (edgeOf (X := Y) d) (l _) (r _)

theorem iso_either [X.Quasicategory] {f : Δ[1] ⊗ Y ⟶ X} (g : Good f)
    (i j : Fin 2) (e : Y _⦋1⦌) :
    IsoEdge (X := X) ((endAt _ i ≫ f).app _ e) ↔
      IsoEdge (X := X) ((endAt _ j ≫ f).app _ e) := by
  have d := related_iff_isoEdge (Inv.related f g) e
  fin_cases i <;> fin_cases j
  · rfl
  · exact d
  · exact d.symm
  · rfl


open Tamsamani (Delta)
open Large (encode)

theorem time_cases (b : Delta 1 1) :
    b = Delta.ident 1 ∨ ∃ i, b = Prism.stamp i 1 := by
  by_cases h : b.app 0 = b.app 1
  · right
    refine ⟨b.app 1,Delta.ext ?_⟩
    intro r
    fin_cases r
    · exact h
    rfl
  left
  have e := b.mono 0 1 (by decide)
  apply Delta.ext
  intro r
  change b.app r = r
  fin_cases r
  · exact Fin.ext (show (b.app 0).val = 0 by omega)
  exact Fin.ext (show (b.app 1).val = 1 by omega)

theorem good_times {f : Δ[1] ⊗ Y ⟶ X} (g : Good f)
    (b : Delta 1 1) (z : Y _⦋0⦌) :
    IsoEdge (X := X) (f.app _ (encode b,Y.σ 0 z)) := by
  rcases time_cases b with rfl | ⟨j,rfl⟩
  · exact g z
  exact (isoEdge_id (X := Y) z).map (endAt Y j ≫ f)

theorem good_mixed [X.Quasicategory] {f : Δ[1] ⊗ Y ⟶ X} (g : Good f)
    (j : Fin 2) (d : Y _⦋1⦌) (h : IsoEdge (X := X) ((endAt _ j ≫ f).app _ d))
    (b : Delta 1 1) : IsoEdge (X := X) (f.app _ (encode b,d)) := by
  refine mixed_edge f (encode b) d (good_times g b) ?_
  intro z
  let i := (Large.decode z).app 0
  have e : z = encode (Prism.stamp i 0) := by
    apply SSet.stdSimplex.objEquiv.injective
    ext r
    fin_cases r
    rfl
  rw [e]
  exact (iso_either g j i d).mp h

end
end WeakUnits.Geometry.Joyal
