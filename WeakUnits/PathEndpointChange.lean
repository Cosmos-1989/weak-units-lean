module
public import WeakUnits.EdgeExtension

@[expose] public section

/-! # Moving the endpoint of a homotopy relative to a subspace -/
namespace WeakUnits.Rezk.Kan.MG
open Tamsamani Transfer
open Ordinary (Relative RelFun)
noncomputable section
variable {C D : Relative.{1,0}} {X Y : Space.{1} 1} {m n k : Nat}
namespace Edges

open Classical
variable {Z : Space.{1} 1} (i : Hom X Y) (u v : Hom (cylinder Y) Z)

def wall : Part (cylinder Y) where
  has {_ k} z := (range i).has z.2 ∨ z.1 = atTime 0 k ∨ z.1 = atTime 1 k
  stable := by
    rintro p q k l b s ⟨t,x⟩ h
    change (range i).has x ∨ t = atTime 0 l ∨ t = atTime 1 l at h
    rcases h with h|rfl|rfl
    · exact .inl ((range i).stable b s h)
    · exact .inr (.inl rfl)
    exact .inr (.inr rfl)

def change {p : Shape 1} (s t : Delta k 1) (y : Y.pt p k) :=
  if t = atTime 1 k then v.app (s,y) else u.app (t,y)

theorem distinct (k : Nat) : atTime 0 k ≠ atTime 1 k :=
  fun h => (by decide : (0 : Fin 2) ≠ 1) (congrArg (fun t => t.app 0) h)

variable {i u v} (fixes : (cyl i).comp v = (forget X).comp (i.comp (evaluate u 1)))

include fixes in
theorem unchanged {p : Shape 1} (s t : Delta k 1) (x : X.pt p k) :
    change u v s t (i.app x) = u.app (t,i.app x) := by
  unfold change
  split
  · next h => subst t; exact app_eq fixes (s,x)
  rfl

def vary (i : Hom X Y) (u v : Hom (cylinder Y) Z)
    (f : (cyl i).comp v = (forget X).comp (i.comp (evaluate u 1))) :
    Hom (cylinder (wall i).obj) Z where
  app a := change u v a.1 a.2.val.1 a.2.val.2
  nat := by
    rintro p q k l b s ⟨a,⟨⟨t,y⟩,h⟩⟩
    change ((∃ x, i.app x = y) ∨ t = atTime 0 l ∨ t = atTime 1 l) at h
    change change u v (s.comp a) (s.comp t) (Y.res b s y) = Z.res b s (change u v a t y)
    rcases h with ⟨x,rfl⟩|rfl|rfl
    · rw [← i.nat,unchanged f,unchanged f,i.nat]
      exact u.nat b s (t,i.app x)
    · change change u v (s.comp a) (atTime 0 k) _ = _
      simp only [change,distinct,ite_false]
      exact u.nat b s (atTime 0 l,y)
    change change u v (s.comp a) (atTime 1 k) _ = _
    simp only [change,ite_true]
    exact v.nat b s (a,y)

end Edges
end
end WeakUnits.Rezk.Kan.MG
