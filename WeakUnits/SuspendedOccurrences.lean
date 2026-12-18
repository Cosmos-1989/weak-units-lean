module
public import WeakUnits.EdgeImages

@[expose] public section

/-! # Occurrences above a suspended globe are occurrences in the unique crossed slot -/
namespace WeakUnits.Theta
open Site
namespace Expansion
variable {C : Cat} {S : Support C} {x y z t g u : C.Obj}

open Collapse.Wreath Strings
open Pasting (Arrow)
open Support (wreathSystem)
variable {X Y Z : Shape C} {m n : Nat}


variable {f : Hom X Y} {j : Fin Y.len} {w : C.hom g (Y.slot j)}
  (k : S.inert w) {i : Fin X.len} (v : Cross f.outer i j)
include k v

theorem slot_contains (r : C.hom x (X.slot i)) :
    Inside (wreathSystem S) (mul (edge i r) f) (edge j w) ↔
      Inside S (C.mul r (f.inner i j v)) w := by
  rw [in_edge _ _ _ k]
  constructor
  · rintro ⟨a,h,q⟩
    obtain rfl : a = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    rw [component _ _ _ _ _ (hit_edge i r) v] at q
    exact q
  intro h
  refine ⟨(0 : Fin 1),compose_cross (hit_edge i r) v,?_⟩
  erw [component _ _ _ _ _ (hit_edge i r) v]
  exact h

def above (a : Occurs S (f.inner i j v) w) : Occurs (wreathSystem S) f (edge j w) :=
  ⟨_,edge i a.cell,edge_globe a.small,edge_inert a.inert,(slot_contains k v _).mpr a.covers⟩

theorem above_sub {a b : Occurs S (f.inner i j v) w} (h : a.Sub b) :
    (above k v a).Sub (above k v b) := by
  obtain ⟨r,e⟩ := h
  refine ⟨up r,?_⟩
  change mul _ (edge _ b.cell) = edge _ a.cell
  erw [up_edge,e]

theorem above_onto (a : Occurs (wreathSystem S) f (edge j w)) :
    ∃ b, above k v b = a := by
  obtain ⟨R,r,g,t,q⟩ := a
  rcases globe_cases _ g with rfl|⟨x,u,rfl⟩
  · obtain ⟨b,_⟩ := (in_edge (mul r f) _ _ k).mp q
    exact Fin.elim0 b
  obtain ⟨l,r,h,rfl⟩ := inert_single S t
  obtain ⟨s,p,_⟩ := (in_edge (mul (edge l r) f) _ _ k).mp q
  obtain ⟨b,d,z⟩ := split_cross p
  obtain rfl := edge_unique l d
  obtain rfl := same_slot v z
  exact ⟨⟨x,r,u,h,(slot_contains k v _).mp q⟩,rfl⟩

theorem connected_above (a : Connected S (f.inner i j v) w) :
    Connected (wreathSystem S) f (edge j w) := by
  intro D p l
  obtain ⟨d,r⟩ := a (fun b => p (above k v b)) (fun _ _ h => l _ _ (above_sub k v h))
  refine ⟨d,fun b => ?_⟩
  obtain ⟨t,rfl⟩ := above_onto k v b
  exact r t
end Expansion
end WeakUnits.Theta
