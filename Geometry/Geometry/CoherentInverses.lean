module
public import Geometry.WalkingCoordinates

@[expose] public section

/-! # Lifting coherent isomorphisms over a specified invertible edge -/

namespace WeakUnits.Geometry.Joyal
open CategoryTheory Opposite SSet Limits
open scoped Simplicial
noncomputable section
universe u
variable {X Y Z W : SSet.{u}} {m n : ℕ} {p : X ⟶ Y} {i : Fin (n + 2)}

open SSet.HomotopyCategory (homMk)
variable {a b c : X _⦋0⦌}

open SimplicialHo (interval arc bitIso bit)
open Alternating (zig)

theorem extend_over [X.Quasicategory] [Y.Quasicategory] [InnerFibration p]
    (f : X.Edge a b) (h : IsIso (homMk f)) (g : interval ⟶ Y)
    (u : p.app _ f.edge = g.app _ (arc 0 1).edge) :
    ∃ t : interval ⟶ X, t.app _ (arc 0 1).edge = f.edge ∧ t ≫ p = g := by
  rw [arc_zig] at u ⊢
  let v := Alternating.assemble (g := g) (p := p) ((isIso_iff f).mp h) u
  exact ⟨v.map,v.begins,v.commutes⟩

theorem extend [X.Quasicategory] (f : X.Edge a b) (h : IsIso (homMk f)) :
    ∃ t : interval ⟶ X, t.app _ (arc 0 1).edge = f.edge := by
  let _ := terminal_quasi.{u}
  have k : (terminal.from X).app _ f.edge =
      (terminal.from interval).app _ (arc.{u} 0 1).edge :=
    yonedaEquiv.symm.injective (Subsingleton.elim _ _)
  obtain ⟨t,s,_⟩ := extend_over (p := terminal.from X) f h _ k
  exact ⟨t,s⟩

theorem iso_of_extend (f : X.Edge a b) (t : interval ⟶ X)
    (h : t.app _ (arc 0 1).edge = f.edge) : IsIso (homMk f) := by
  apply (isIso_iff f).mpr
  rw [← h]
  apply (isIso_iff ((arc 0 1).map t)).mp
  rw [← SSet.mapHomotopyCategory_map_homMk]
  exact ((mapHomotopyCategory t).mapIso (bitIso 0 1)).isIso_hom

theorem lift_coherent [X.Quasicategory] [Y.Quasicategory] [InnerFibration p]
    (f : X.Edge a b) (h : IsIso (homMk f)) (g : coherentIso ⟶ Y)
    (u : p.app _ f.edge = g.app _ coherentIso.hom.edge) :
    ∃ t : coherentIso ⟶ X, t.app _ coherentIso.hom.edge = f.edge ∧ t ≫ p = g := by
  have v : p.app _ f.edge = (walking.inv ≫ g).app _ (arc 0 1).edge := by
    rw [arc_zig]
    exact u.trans (congrArg (g.app _) from_edge.symm)
  obtain ⟨t,s,b⟩ := extend_over (p := p) f h _ v
  refine ⟨walking.hom ≫ t,?_,by rw [Category.assoc,b,Iso.hom_inv_id_assoc]⟩
  rw [arc_zig] at s
  exact (congrArg (t.app _) on_edge).trans s

theorem coherent_iff [X.Quasicategory] (f : X.Edge a b) :
    IsIso (homMk f) ↔ ∃ t : coherentIso ⟶ X, t.app _ coherentIso.hom.edge = f.edge := by
  constructor
  · intro h
    obtain ⟨t,r⟩ := extend f h
    rw [arc_zig] at r
    exact ⟨walking.hom ≫ t,(congrArg (t.app _) on_edge).trans r⟩
  rintro ⟨t,r⟩
  apply iso_of_extend f (walking.inv ≫ t)
  rw [arc_zig]
  exact (congrArg (t.app _) from_edge).trans r

end
end WeakUnits.Geometry.Joyal
