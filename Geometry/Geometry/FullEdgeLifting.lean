module
public import Geometry.StrictEdgeLifting
public import Geometry.FullSubcomplex

@[expose] public section

/-! # Edge lifting for inner fibrations presenting a full subquasicategory -/

namespace WeakUnits.Geometry.Joyal
open CategoryTheory Opposite SSet Limits
open scoped Simplicial
noncomputable section
universe u
variable {X Y Z W : SSet.{u}} {m n : ℕ} {p : X ⟶ Y} {x y : X _⦋0⦌}
open SSet.HomotopyCategory (homMk)
open MonoidalCategory MonoidalClosed
open SimplicialHo (diagrams Categorical)

theorem two_vertices (d : op ⦋1⦌ ⟶ op ⦋0⦌) :
    d = (SimplexCategory.δ 1).op ∨ d = (SimplexCategory.δ 0).op := by
  have u : ∀ j : Fin 2, j = 0 ∨ j = 1 := by decide
  rcases u (d.unop 0) with h | h
  · left
    apply Quiver.Hom.unop_inj
    ext i
    fin_cases i
    exact congrArg Fin.val h
  right
  apply Quiver.Hom.unop_inj
  ext i
  fin_cases i
  exact congrArg Fin.val h

def lift_full_edge {P : Y _⦋0⦌ → Prop} {a b : (full P : SSet) _⦋0⦌}
    (t : Y.Edge a.val b.val) : (full P : SSet).Edge a b :=
  Edge.mk ⟨t.edge,by
    intro d
    rcases two_vertices d with rfl | rfl
    · exact (congrArg P t.src_eq).mpr (full_at a)
    exact (congrArg P t.tgt_eq).mpr (full_at b)⟩ (Subtype.ext t.src_eq) (Subtype.ext t.tgt_eq)

theorem lift_edge_full_image [X.Quasicategory] [Y.Quasicategory] [InnerFibration p]
    {P : Y _⦋0⦌ → Prop} (j : X ⟶ (full P : SSet)) (h : Categorical j)
    (k : j ≫ (full P).ι = p) (b : Y.Edge (p.app _ x) (p.app _ y)) :
    ∃ e : X.Edge x y, e.map p = b := by
  subst p
  let _ := full_quasi P
  let _ := Marked.on_ho h
  let c := lift_full_edge (P := P) (a := j.app _ x) (b := j.app _ y) b
  obtain ⟨a,r⟩ := SimplicialHo.single (K := X) (x := x) (y := y)
    ((mapHomotopyCategory j).preimage (X := HomotopyCategory.mk x) (Y := HomotopyCategory.mk y) (homMk c))
  have v : homMk (a.map j) = homMk c := by
    rw [← mapHomotopyCategory_map_homMk,r]
    exact (mapHomotopyCategory j).map_preimage (X := HomotopyCategory.mk x)
      (Y := HomotopyCategory.mk y) (homMk c)
  have t := congrArg (mapHomotopyCategory (full P).ι).map v
  rw [mapHomotopyCategory_map_homMk,mapHomotopyCategory_map_homMk] at t
  exact lift_representative a b t

end
end WeakUnits.Geometry.Joyal
