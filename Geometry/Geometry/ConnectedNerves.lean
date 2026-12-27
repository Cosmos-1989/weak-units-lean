module
public import Geometry.SimplexCover
public import WeakUnits.Obstruction

@[expose] public section

/-! # Routes and path connectedness of an ordinary nerve -/

namespace WeakUnits.Geometry
open CategoryTheory Opposite
open scoped Simplicial

noncomputable section

open SSet Convexity
open scoped BigOperators

open scoped unitInterval
open Pasting
variable {m n : ℕ} {X Y : Pasting.Simp} {B : TopCat.{0}}

open IntegralPath
variable {J : Ordinary.Category.{0,0}} {a b : J.Obj}

def corner (i : Fin (n+1)) : Pasting.Arrow 0 n :=
  ⟨fun _ _ => i.val,fun _ _ => Nat.le_of_lt_succ i.isLt,fun _ _ _ _ _ => le_rfl⟩

theorem corner_point (s : X.obj n) (i : Fin (n+1)) :
    vertex X (X.act (corner i) s) = atSimplex X s (StdSimplex.single i) := by
  rw [vertex,atSimplex_act,StdSimplex.map_single]
  rfl

theorem corner_joined (s : X.obj n) (i : Fin (n+1)) (p : Point n) :
    Joined (vertex X (X.act (corner i) s)) (atSimplex X s p) := by
  rw [corner_point]
  exact (PathConnectedSpace.joined _ _).map (atSimplex X s).continuous

theorem initial_joined (s : Bar.String J n) (p : Point n) :
    Joined (point (s.obj 0 (Nat.zero_le _))) (atSimplex (Bar.nerve J) s p) := by
  have w : (Bar.nerve J).act (corner 0) s =
      Bar.String.const (s.obj 0 (Nat.zero_le _)) 0 :=
    Bar.String.ext (fun _ _ => rfl) (fun _ _ _ _ => heq_of_eq (s.unit 0 _))
  rw [point,← w]
  exact corner_joined (X := Bar.nerve J) (n := n) s 0 p

def route (r : Obstruction.Route J.Hom a b) : Path (point a) (point b) := by
  induction r with
  | start => exact Path.refl _
  | next _ e ih => exact ih.trans (path e)
  | prev _ e ih => exact ih.trans (path e).symm

theorem connected_nerve (h : ∃ a, Obstruction.Connected J.Hom a) :
    PathConnectedSpace (space (Bar.nerve J)) := by
  obtain ⟨v,h⟩ := h
  have join : ∀ y : space (Bar.nerve J), Joined (point v) y := by
    intro y
    obtain ⟨n,s,p,rfl⟩ := simplex_surjective y
    exact Joined.trans ⟨route (h _).some⟩ (initial_joined s p)
  exact ⟨⟨point v⟩,fun x y => (join x).symm.trans (join y)⟩

end
end WeakUnits.Geometry
