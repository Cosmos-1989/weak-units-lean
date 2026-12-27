module
public import Geometry.RightTriangles

@[expose] public section

/-! # Right fibrations reflect isomorphisms and lift them at a specified source -/

namespace WeakUnits.Geometry.Joyal
open CategoryTheory Opposite SSet Limits
open scoped Simplicial
noncomputable section
universe u
variable {X Y Z W : SSet.{u}} {m n : ℕ} {p : X ⟶ Y} {i : Fin (n + 2)}

open SSet.HomotopyCategory (homMk)
variable {a b c : X _⦋0⦌}

theorem inverse_edge [X.Quasicategory] (f : X.Edge a b) (e : IsIso (homMk f)) :
    ∃ g : X.Edge b a, Nonempty (Edge.CompStruct f g (Edge.id a)) ∧
      Nonempty (Edge.CompStruct g f (Edge.id b)) := by
  obtain ⟨g,r⟩ := SimplicialHo.single (inv (homMk f))
  exact ⟨g, comp_iff.mpr (by rw [r, IsIso.hom_inv_id, HomotopyCategory.homMk_id]),
    comp_iff.mpr (by rw [r, IsIso.inv_hom_id, HomotopyCategory.homMk_id])⟩

theorem RightFib.reverse (d : RightFib p) [Y.Quasicategory] (f : X.Edge a b)
    (h : IsIso (homMk (f.map p))) :
    ∃ g : X.Edge b a, homMk g ≫ homMk f = 𝟙 _ ∧ IsIso (homMk (g.map p)) := by
  obtain ⟨w,⟨l⟩,⟨r⟩⟩ := inverse_edge (f.map p) h
  have v : p.app _ (Edge.id b).edge = Y.δ 1 r.simplex :=
    (congrArg Edge.edge (Edge.map_id b p)).trans r.d₁.symm
  obtain ⟨g,a,⟨s⟩⟩ := d.triangle f (Edge.id b) r.simplex r.d₀.symm v
  refine ⟨g, (HomotopyCategory.homMk_comp_homMk s).trans (HomotopyCategory.homMk_id b),?_⟩
  rw [show g.map p = w from Edge.ext (a.trans r.d₂)]
  exact ⟨homMk (f.map p), (HomotopyCategory.homMk_comp_homMk r).trans
    (HomotopyCategory.homMk_id _), (HomotopyCategory.homMk_comp_homMk l).trans
    (HomotopyCategory.homMk_id _)⟩

theorem RightFib.reflects (d : RightFib p) [Y.Quasicategory] (f : X.Edge a b)
    (h : IsIso (homMk (f.map p))) : IsIso (homMk f) := by
  obtain ⟨g,t,u⟩ := d.reverse f h
  obtain ⟨w,v,_⟩ := d.reverse g u
  have e : homMk w = homMk f := by
    have h := congrArg (fun r => r ≫ homMk f) v
    simpa only [Category.assoc,t,Category.id_comp,Category.comp_id] using h
  exact ⟨homMk g, e ▸ v, t⟩

theorem RightFib.start (d : RightFib p) [Y.Quasicategory] {v : Y _⦋0⦌}
    (e : Y.Edge (p.app _ a) v) (h : IsIso (homMk e)) :
    ∃ z : X _⦋1⦌, p.app _ z = e.edge ∧ X.δ 1 z = a := by
  obtain ⟨f,⟨l⟩,_⟩ := inverse_edge e h
  obtain ⟨w,b,c⟩ := d.edge a f.edge f.tgt_eq.symm
  let g : X.Edge (X.δ 1 w) a := Edge.mk w rfl c
  have t : p.app _ (Edge.id a).edge = Y.δ 1 l.simplex :=
    (congrArg Edge.edge (Edge.map_id a p)).trans l.d₁.symm
  obtain ⟨k,r,_⟩ := d.triangle g (Edge.id a) l.simplex (b.trans l.d₀.symm) t
  exact ⟨k.edge,r.trans l.d₂,k.src_eq⟩

end
end WeakUnits.Geometry.Joyal
