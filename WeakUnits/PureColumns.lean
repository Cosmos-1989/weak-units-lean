module
public import WeakUnits.BinaryStrings

@[expose] public section

/-! # Refinement of one- and two-column pure presentations -/
namespace WeakUnits.Cells
open Theta Theta.Site Theta.Strings Theta.Collapse.Wreath Fibres
variable {B C : Type} {n d : Nat} {S : Signature B d} {T : Signature C d}
    {i j : Fin 4} {a b c : B} {A : Layer S}
noncomputable section

open Theta.Positive Theta.Positive.Rect Theta.Collapse
namespace Native

variable {P Q : Profile n} {N : System A.next (site n)} {h : d < 4}

open Family.Mark
open Native.String
variable {u v w z : A.X a} {e : A.Ends}

abbrev grow (h : d < 4) (N : System A.next (site n)) : System S (site (n+1)) := extend h N

theorem total_bead (h : d < 4) (P : Profile n) (s : (N.atShape P.shape).X e) :
    total (grow h N) P.one (bead (N := N) s) = bead (N := N) (total N P s) := by
  refine (total_of_active (N := grow h N) (Q := P.one) _ (up_mem P.pos)
    ⟨⟨rfl,rfl⟩,fun _ _ _ => P.active⟩ _).symm.trans ?_
  exact String.up h s _ P.pos

theorem outside_active (x : (theta n).Obj) :
    (Support.thetaSystem (n+1)).active (leg x .out) :=
  ⟨⟨rfl,rfl⟩,fun _ _ _ => (Support.thetaSystem n).active_id _⟩

theorem total_bin (h : d < 4) (s : Cells.Hom (headLayer N) u v)
    (t : Cells.Hom (headLayer N) v w) :
    total (grow h N) (Profile.disk n).two (bin (N := N) s t) =
      bead (N := N) ((headLayer N).op (high h u v w) s t) := by
  refine (total_of_active (N := grow h N) (Q := (Profile.disk n).two) _
    (positive_leg (site n) _ .out) (outside_active _) _).symm.trans ?_
  exact outside s t h

namespace Marked
variable (M : Marked (grow h N))

theorem suspended (r : P.large) (q : Q.large)
    (f : (theta n).hom P.shape Q.shape) (p : (site n).has f)
    (k : (Support.thetaSystem n).active f) (s : (N.atShape Q.shape).X e) :
    M.holds P.one (Profile.single r) (bead (N := N) ((N.pull f p).val _ s)) ↔
      M.holds Q.one (Profile.single q) (bead (N := N) s) := by
  exact (iff_of_eq (congrArg (M.holds P.one (Profile.single r))
    (String.up (N := N) h s f p).symm)).trans
    (M.refine (Profile.single r) (Profile.single q) (Strings.up f) (up_mem p)
      ⟨⟨rfl,rfl⟩,fun _ _ _ => k⟩ (bead (N := N) s))

theorem split_column (r : P.large) (s : Cells.Hom (N.atShape P.shape) u v)
    (t : Cells.Hom (N.atShape P.shape) v w) :
    M.holds P.one (Profile.single r) (bead (N := N) ((N.atShape P.shape).op (high h _ _ _) s t)) ↔
      M.holds (Profile.disk n).two (Profile.disk n).pair
        (bin (N := N) (total N P s) (total N P t)) := by
  refine Iff.trans ?_ (b := M.holds P.two P.pair (bin (N := N) s t)) ?_
  · exact (iff_of_eq (congrArg (M.holds P.one (Profile.single r))
      (outside (N := N) s t h).symm)).trans
      (M.refine (Profile.single r) P.pair _ (positive_leg _ _ .out) (outside_active _)
        (bin (N := N) s t))
  · exact (M.refine (Profile.disk n).pair P.pair (expandMap P.arrow 2) (expanded _ P.pos 2)
      ⟨⟨rfl,rfl⟩,fun _ _ _ => P.active⟩ (bin (N := N) s t)).symm.trans
        (iff_of_eq (congrArg (M.holds (Profile.disk n).two (Profile.disk n).pair)
          (bin_along (N := N) s t h P.arrow P.pos)))

end Marked

end Native
end
end WeakUnits.Cells
