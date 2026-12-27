module
public import WeakUnits.OuterExpansion

@[expose] public section

/-! # Extending one labelled pair relative to the parameter subspace -/
namespace WeakUnits.Rezk.Kan
open Tamsamani Transfer
noncomputable section
open Classical
universe u v w z
namespace MG
variable {m n k l a b : Nat} {p q r : Shape 1}
open CSS (row rowMap spine walking origin)
open Rows (act)
variable {Z : Space.{1} 1} {T : Space.{u} 0}
namespace Pin
open Repeat
variable {A B D : Space.{0} 1} {a : Hom (row 1) A} {b : Hom (row 1) B} {i : Hom A B}
variable {X Y : Space.{1} 1} {f : Hom X Y}
    {e : Hom (row 1) A} {v : Hom B Y}
variable {u : Hom A X} {C : Charts B} {s r : Hom (row (m+2)) B}
namespace Stage
variable (d : Stage u f v i C m) (h : Expansion e i C) (c : C m s)

def initial (j : Mono i) (w : u.comp f = i.comp v) (C : Charts B) : Stage u f v i C 0 where
  lab := {
    graph x y := ∃ z, i.app z = x ∧ u.app z = y
    unique := by
      rintro p k x y z ⟨a,rfl,rfl⟩ ⟨b,l,rfl⟩
      exact congrArg u.app (j _ _ l).symm
    stable := by
      rintro p q k l a b x y ⟨z,rfl,rfl⟩
      exact ⟨_,i.nat a b z,u.nat a b z⟩
    valid := by
      rintro p k x y ⟨z,rfl,rfl⟩
      exact app_eq w z }
  base x := ⟨x,rfl,rfl⟩
  dom x := by
    constructor
    · rintro ⟨_,z,a,_⟩
      exact .inl ⟨z,a⟩
    rintro (⟨z,rfl⟩|⟨n,a,_⟩)
    · exact ⟨_,z,rfl,rfl⟩
    omega

def rim (h : Expansion e i C) (c : C m s) : Hom (horn m).obj X where
  app x := ((d.dom _).mpr (h.old c _ x.property)).choose
  nat a b x := d.lab.unique ((d.dom _).mpr (h.old c _ ((horn m).obj.res a b x).property)).choose_spec
    (by
      change d.lab.graph (s.app ((row (m+2)).res a b x.val)) _
      rw [s.nat]
      exact d.lab.stable a b ((d.dom _).mpr (h.old c _ x.property)).choose_spec)

include h c in
theorem on_rim (x : (horn m).obj.pt p k) :
    d.lab.graph (s.app x.val) ((d.rim h c).app x) :=
  ((d.dom _).mpr (h.old c _ x.property)).choose_spec

include h c in
theorem pinned (w : Fixed e u) : Fixed (hornEdge m) (d.rim h c) := by
  have t : (hornEdge m).comp (d.rim h c) = e.comp u := by
    apply Hom.ext
    intro p k x
    apply d.lab.unique (d.on_rim h c ((hornEdge m).app x))
    exact (app_eq (h.edge c) x).symm ▸ d.base (e.app x)
  unfold Fixed
  rw [t]
  exact w

structure Cell (d : Stage u f v i C m) (s : Hom (row (m+2)) B) where
  fill : Hom (row (m+2)) X
  ok : fill.comp f = s.comp v
  on_old : ∀ {p k} (x : (row (m+2)).pt p k), ¬ Full x →
    d.lab.graph (s.app x) (fill.app x)

include h c in
theorem cell (w : Fixed e u) (k : Solve (hornEdge m) (incl (horn m)) f) :
    Nonempty (Cell d s) := by
  obtain ⟨g,l,r⟩ := k _ (s.comp v) (d.pinned h c w)
    (Hom.ext fun t => d.lab.valid (d.on_rim h c t))
  exact ⟨⟨g,r,fun x t => (app_eq l ⟨x,t⟩).symm ▸ d.on_rim h c ⟨x,t⟩⟩⟩

end Stage

end Pin

end MG

end
end WeakUnits.Rezk.Kan
