module
public import WeakUnits.RowStraightening

@[expose] public section

/-! # Homotopy invariance of the object-row replacement -/
namespace WeakUnits.Theta
open Site

open Pasting (Arrow Simp Map simplex)
variable {C : Cat} {X Y Z T : Pre C} {K L M : Simp} {x y : C.Obj} {n m : Nat}

namespace Positive
open Strings Collapse.Wreath
variable {D : Cat} {W : Wide C} {V : Wide D} {F : Index V W}

open Pasting (KanFibration TrivialFibration KanObject HEquiv Homotopic Homotopy)

namespace Rect
noncomputable section
namespace Prolong
open Unital (outer)
open Pasting (SimpIso)
open Ran (identical)
variable {s t r : C.Obj} {a b d : Nat}

namespace Fixed

open Unital.Ordinal (atVertex)
variable {R Q : Space (lattice C)}

open Pasting.Families (pi atCoord kan)
open Pasting.MappingPath (by_fibres right_kan first_equiv)
open Pasting (PartialMap val_eq)
open Bar.Diagram.NatMap (kan_seq)

theorem projection {I : Type} (i : I) (k : KanObject K) :
    KanFibration (atCoord (fun _ : I => K) i) := by
  classical
  intro Z U V u w p t e
  have l (j : I) : ∃ r : PartialMap V K, r.restr u = p.post (atCoord (fun _ => K) j) ∧
      (j = i → r = t) := by
    by_cases r : j = i
    · subst j
      exact ⟨t,e.symm,fun _ => rfl⟩
    obtain ⟨s,h⟩ := k u w (p.post (atCoord (fun _ => K) j))
    exact ⟨s,h,fun h => (r h).elim⟩
  exact ⟨⟨fun z b j => (l j).choose.val z b,fun v z b => funext fun j =>
    (l j).choose.natural v z b⟩,PartialMap.ext fun z b => funext fun j =>
    val_eq (l j).choose_spec.1 z b,(l i).choose_spec.2 rfl⟩

variable (k : Fibrant R)
include k

theorem kan_rows : KanRows (obj R) := by
  rintro ⟨a,t⟩
  exact KanFibration.domain (right_kan (q := labels R a t) (vertices_kan k a t))
    (kan (fun _ => Probes.object_kan k _))

theorem forget_weak (h : Globular R) : (forget R).Weak := by
  rintro ⟨a,t⟩
  let f := vertices R a t
  let u := labels R a t
  have v : KanFibration f := vertices_kan k _ _
  have e : HEquiv u := Pasting.Families.equiv (f := fun _ : Fin (a+1) => constant R t)
    (fun _ => h t) (fun _ => Probes.object_kan k _) (fun _ => Probes.object_kan k _)
  exact by_fibres (Pasting.Fork.last f u) f (g := u) (fun t => t.meet) (right_kan v) v
    (kan fun _ => Probes.object_kan k _) (kan fun _ => Probes.object_kan k _) e first_equiv

theorem read_kan (t : C.Obj) (i : Fin (a+1)) : KanFibration (vread (obj R) t i) := by
  let v := vertices R a t
  let q := labels R a t
  let e := (objects R).iso t
  have b : KanFibration ((Pasting.Fork.last v q).thenMap (Pasting.Families.atCoord _ i)) :=
    kan_seq (right_kan (q := q) (vertices_kan k a t))
      (projection i (Probes.object_kan k (0,C.pt)))
  have p : vread (obj R) t i =
      ((Pasting.Fork.last v q).thenMap (Pasting.Families.atCoord _ i)).thenMap e.inv :=
    Pasting.Map.ext fun z => (e.left ((vread (obj R) t i).app z)).symm
  rw [p]
  intro X U V j
  exact kan_seq b (TrivialFibration.kan e.symm.trivial) j

end Fixed

end Prolong
end
end Rect

end Positive
end WeakUnits.Theta
