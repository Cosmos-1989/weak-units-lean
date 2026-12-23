module
public import WeakUnits.InnerMarks

@[expose] public section

/-! # Descent along the positive wreath construction -/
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

namespace Marked
variable (M : Marked (grow h N))

variable {F : ∀ e, (headLayer N).X e → Prop}
  (op : ∀ {i a b c} (p : A.next.P i a b c) (x : (headLayer N).X a) (y : (headLayer N).X b),
      F c ((headLayer N).op p x y) ↔ M.inside.root.test p x y)
  (diag : ∀ {P : Profile n} (u : P.large) {a} (x : (N.atShape P.shape).X a),
      F _ (total N P x) ↔ M.inside.holds P u x)

include op in
theorem outer_op (p : S.P i a b c) (x : (headLayer (grow h N)).X a)
    (y : (headLayer (grow h N)).X b) :
    readHead N F c ((headLayer (grow h N)).op p x y) ↔ M.root.test p x y := by
  obtain ⟨_,_,r,rfl⟩ := as_bead (N := N) (x := (topGlobe n).obj) x
  obtain ⟨_,_,s,rfl⟩ := as_bead (N := N) (x := (topGlobe n).obj) y
  exact (iff_of_eq (congrArg (readHead N F c) (bead_mul (N := N) p r s))).trans
    ((op (low p _ _ _ _) r s).trans (M.flag_low p r s))

include op in
theorem outer_two (x : String N a (rep (topGlobe n).obj 2)) :
    readHead N F _ (total (grow h N) (Profile.disk n).two x) ↔
      M.holds (Profile.disk n).two (Profile.disk n).pair x := by
  obtain ⟨_,_,_,s,t,rfl⟩ := as_bin x
  exact (iff_of_eq (congrArg (readHead N F a) (total_bin (N := N) h s t))).trans
    ((op (high h _ _ _) s t).trans (M.flag_high s t))

include op diag in
theorem outer_all {R : Profile (n+1)} (k : R.large) (x : ((grow h N).atShape R.shape).X a) :
    readHead N F _ (total (grow h N) R x) ↔ M.holds R k x := by
  by_cases l : R.outer.len ≤ 1
  · obtain ⟨Y,rfl⟩ := Profile.short l
    obtain ⟨_,_,s,rfl⟩ := as_bead (N := N) (x := Y.shape) x
    exact (iff_of_eq (congrArg (readHead N F a) (total_bead (N := N) h Y s))).trans
      (diag (Profile.unone k) s)
  obtain ⟨f,p,t⟩ := R.binary (Nat.lt_of_not_ge l)
  exact (iff_of_eq (congrArg (readHead N F a)
    (total_active (N := grow h N) (P := (Profile.disk n).two) (Q := R) f p t x).symm)).trans
    ((M.outer_two op (((grow h N).pull f p).val _ x)).trans
      (M.refine (Profile.disk n).pair k f p t x))

end Marked

theorem Descends.step (h : d < 4) (v : Descends N) : Descends (grow h N) where
  exists_mark M := by
    obtain ⟨F,op,diag⟩ := v.exists_mark M.inside
    exact ⟨readHead N F,M.outer_op op,fun {_} k {_} x => M.outer_all op diag k x⟩

end Native
end
end WeakUnits.Cells
