module
public import WeakUnits.RelativeGenerator

@[expose] public section

/-! # Weak unit markings and the natural comparison from the marked bridge -/
namespace WeakUnits.Rewriting.Construction
open Theta Site Collapse Interval Enriched Boundary Computad NerveStep
variable {X Y Z : Pre (theta 4)}
    {A : Paths X} {A' : Paths Y} {A'' : Paths Z}
    {B : Plane A} {B' : Plane A'} {B'' : Plane A''}
noncomputable section

open Cells Computad.Ambient Theta.Positive
namespace Representative
variable {U : Representative X} {V : Representative Y} {W : Representative Z}
    {x : (theta 4).Obj} {m : Nat}

namespace Morphism
variable (p : Morphism U V) (q : Morphism V W)

open Realization
variable (e : StrictMap.Unital p.strict) (b : StrictMap.Unital q.strict)

open Outer.Comparison (unitImage)
theorem keeps {B C J K : Type} {d : Nat} {S : Cells.Signature B d} {T : Cells.Signature C d}
    {b : FaceMap S T} {L : Cells.Layer S} {M : Cells.Layer T} {R : Cells.Layer L.next} {N : Cells.Layer M.next}
    {p : Cells.Step b L M} {q : Cells.Step p.next R N} {i : Fin 4} {h : i.val = d}
    {r : Cells.Parallel R} {s : Cells.Parallel N} (k : StrictMap.Keeps p q i h r s)
    (j : ∀ {a}, R.X a → J) (l : ∀ {a}, N.X a → K) (f : J → K)
    (m : ∀ a t, l (q.val a t) = f (j t)) (v : J) :
    unitImage R i h r j v → unitImage N i h s l (f v) := by
  rintro ⟨a,x,t,u,rfl⟩
  exact ⟨b.map a,p.val a x,q.val _ t,k a x t u,m _ _⟩

def marked (e : StrictMap.Unital p.strict) : Marking.Hom U.marks V.marks where
  map := p.positive
  keep := by
    intro i
    change Fin 4 at i
    have cases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
    rcases cases with rfl|rfl|rfl|rfl
    · exact keeps e.one U.j₁ V.j₁ ((p.positive.val disk₁).app (m := 0))
        (fun _ x => Subtype.ext (p.transfer.path_map (x := disk₁) x.path).symm)
    · exact keeps e.two U.j₂ V.j₂ ((p.positive.val disk₂).app (m := 0))
        (fun _ x => Subtype.ext (p.transfer.grid_map (x := disk₂) x.grid).symm)
    · exact keeps e.three U.j₃ V.j₃ ((p.positive.val disk₃).app (m := 0)) (fun _ _ => rfl)
    exact keeps e.four U.j₄ V.j₄ ((p.positive.val disk₄).app (m := 0)) (fun _ _ => rfl)

def intermediate (e : StrictMap.Unital p.strict) : Marking.Hom U.bridgeMarks V.bridgeMarks where
  map := p.between
  keep := by
    intro i v t
    have k := (p.marked e).keep i ((U.left.val _).app v) t
    have d := congrArg (fun f : Mor U.bridge V.grids.discrete => (f.val _).app v) p.natural_left
    exact (congrArg (V.marks.has i) d).mpr k

theorem left_square : (p.intermediate e).seq V.firstLeg = U.firstLeg.seq (p.marked e) :=
  Marking.Hom.ext p.natural_left

theorem first_natural :
    (send (p.intermediate e)).thenMap (send V.firstLeg) =
      (send U.firstLeg).thenMap (send (p.marked e)) :=
  (send_comp _ _).symm.trans ((congrArg send (p.left_square e)).trans (send_comp _ _))

theorem second_natural (k : Outer.Rezk X) (l : Outer.Rezk Y) :
    (send (p.intermediate e)).thenMap (V.rightLeg l) =
      (U.rightLeg k).thenMap (Lambda.map p.target) :=
  (Lambda.link_square _ _ (U.targetComplete k) U.right (U.right_marked k)
    (V.targetComplete l) V.right (V.right_marked l)
    (p.intermediate e) p.target p.natural_right.symm).symm
end Morphism
end Representative
end
end WeakUnits.Rewriting.Construction
