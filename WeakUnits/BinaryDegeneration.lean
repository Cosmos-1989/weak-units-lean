module
public import WeakUnits.FoldedBinaryFace
public import WeakUnits.UnitFromPath

@[expose] public section

/-! # Evaluating a binary product with one retained input or two collapsed inputs -/
namespace WeakUnits.Theta.Positive.PureSite
open Site Strings Collapse Rect
open Pasting (Arrow Simp Map TrivialFibration KanObject HEquiv)
noncomputable section
variable {n : Nat} {x y z : (theta n).Obj}


namespace Binary
open Pasting.Arc (atEnd Joins Rel)
variable {i : Fin 2} {C : IndexShape} {X : Pre (theta 2)} {Y : Pre (siteCat 2)}

namespace CollapseMap
variable (D : CollapseMap i C)

variable (q : Presents X Y) (k : InjectiveFibrant X) (h : SegalFibrant (system 2) Y)
    {w : (Y.obj (pos i)).obj 0} {c : (Y.obj (place C)).obj 0}

def Input (w : (Y.obj (pos i)).obj 0) (c : (Y.obj (place C)).obj 0)
    (s : (siteCat 2).hom (peak 2) (pos i)) :=
  (∃ t, D.Kept s t ∧ (Y.act s).app w = (Y.act t).app c) ∨
  (D.Dropped s ∧ Fold.Identity twoDisk q ((Y.act s).app w))

variable (e : (down i Y).app w = (D.mask Y).app c)
    (inputs : ∀ j, D.Input q w c (port i j).val)
include k h e inputs

theorem total_path :
    ∃ (x : (X.obj C.val).obj 0) (u : (Y.obj (place C)).obj 1),
      atEnd u 0 = (q.compare.val (place C)).app x ∧ atEnd u 1 = c ∧
      compares i ((D.mask Y).app u) ((D.start q).app x) w (product i) := by
  obtain ⟨x,z⟩ := (q.equivalence C).onto c
  obtain ⟨u,l,r⟩ := Pasting.Families.lift_eq (object_kan q.fibrant (place C)) z
  refine ⟨x,u,l,r,multiply i ?_ ?_ h ?_⟩
  · exact ((D.boundary_start q x).trans (congrArg (D.mask Y).app l.symm)).trans
      (Pasting.Arc.natural _ _ _)
  · exact (e.trans (congrArg (D.mask Y).app r.symm)).trans (Pasting.Arc.natural _ _ _)
  intro j
  rcases inputs j with ⟨t,f,v⟩|⟨f,v⟩
  · exact D.kept_compare _ _ f q x u l (v.trans (congrArg (Y.act t).app r.symm))
  exact D.dropped_compare _ f q k x u l (e.trans (congrArg (D.mask Y).app r.symm)) v

theorem total_live (t : (siteCat 2).hom (peak 2) (place C)) (s : D.Kept (product i) t) :
    Rel (border (n := 2) Y) ((Y.act (product i)).app w) ((Y.act t).app c) := by
  obtain ⟨x,u,l,r,b⟩ := D.total_path q k h e inputs
  have m : Joins (border (n := 2) Y) ((D.slot (product i) Y).app u)
      ((Y.act (product i)).app ((D.start q).app x)) ((Y.act t).app c) :=
    ⟨(Y.act t).app u,(Pasting.Arc.natural _ _ _).symm.trans
      ((congrArg (Y.act t).app l).trans (D.kept_start _ t s q x).symm),
      (Pasting.Arc.natural _ _ _).symm.trans (congrArg (Y.act t).app r),
      (D.kept_mask _ t s u).symm⟩
  exact (Pasting.Arc.Joins.transport (evaluate_fib q.fibrant _) b m).mp (.refl _)

theorem total_unit (s : D.Dropped (product i)) :
    Fold.Identity twoDisk q ((Y.act (product i)).app w) := by
  obtain ⟨x,u,_,_,b⟩ := D.total_path q k h e inputs
  obtain ⟨y,r⟩ := D.dropped_start _ s q x
  apply Fold.identity_from twoDisk q y (top_boundary 2) endsOn ((D.slot (product i) Y).app u)
    (D.dropped_mask _ s u)
  rw [← r]
  exact b

end CollapseMap

end Binary

end
end WeakUnits.Theta.Positive.PureSite
