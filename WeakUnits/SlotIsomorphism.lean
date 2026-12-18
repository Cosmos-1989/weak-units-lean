module
public import WeakUnits.SuspensionSlot

@[expose] public section

/-! # The space of extensions across one edge is the fixed-endpoint mapping space -/
namespace WeakUnits.Theta
open Site

open Pasting (Arrow Simp Map simplex)
variable {C : Cat} {X Y Z T : Pre C} {K L M : Simp} {x y : C.Obj} {n m k : Nat}

namespace Positive
open Strings Collapse.Wreath
variable {D : Cat} {W : Wide C} {V : Wide D} {F : Index V W}

namespace Outer
noncomputable section
open Pasting (KanFibration KanObject TrivialFibration)
open Pasting.Arc (Still Rel atEnd)
open Boundary
variable {X : Pre (wreath C)} {Z : Simp} {A : Boundary (restrict W.step X) Z}

namespace Action
open Twin (panel bothCols)
open Pasting (HEquiv Homotopy Homotopic)
variable {P Q : Pre C} {a b c : (ob X).obj 0} {S : Support C}

namespace Param
open Unital.Repetition (ground)
variable {a b c d : (ob X).obj 0} {R : Shape C}

open Pasting.Arc (fibre)
open Pasting.Lifting (onFibre Qualified)
variable {I J : Sieve R} {w : Hom (susp x) R}

namespace Slot
variable (s : Slot I J w)

theorem endpoints {B : Shape C} {u : Hom B (susp x)} (h : (tips x).has u) :
    ∃ e : Hom (pt C) (susp x), (e = source x ∨ e = target x) ∧
      Theta.mul ((wreath C).last B) e = u := by
  refine ⟨vertex _ _ (u.outer.bound 0 (Nat.zero_le _)),?_,(constant_iff u h).symm⟩
  have a : u.outer.first ≤ 1 := u.outer.bound 0 _
  rcases (show u.outer.first = 0 ∨ u.outer.first = 1 by omega) with e|e
  · exact .inl (point_one e)
  exact .inr (point_one e)

theorem onto (z : (Site.space I X).obj 0) (n : Nat)
    (y : (Room X x (s.start z) (s.stop z)).obj n) :
    ∃ a, (s.read z).app a = y := by
  let p := (Site.space I X).constant z n
  let t := (yoneda (X.level n) (x := susp x) y.val).label
  have eq : s.attach.Agrees p (fun _ => t) := by
    intro B _ u h
    obtain ⟨e,d,rfl⟩ := endpoints h
    have i : I.has (Theta.mul e w) := (s.ends e).mpr (by rcases d with rfl|rfl <;> rfl)
    have a : p.val _ i = (X.act e).app y.val := by
      rcases d with rfl|rfl
      · exact y.property.1.symm
      exact y.property.2.symm
    let f := (wreath C).last B
    exact (Label.congr p _ (I.stable f i) (Theta.assoc _ _ _)).trans
      ((p.natural f _ i).trans ((congrArg (X.act f).app a).trans (X.comp f e y.val)))
  obtain ⟨v,⟨l,r⟩,_⟩ := s.attach.pushout p (fun _ => t) eq
  exact ⟨⟨v,l⟩,Subtype.ext (((v.congr _ _ (Theta.left w)).symm.trans
    (r () (Theta.unit (susp x)))).trans (X.ident y.val))⟩

theorem trivial (z : (Site.space I X).obj 0) : TrivialFibration (s.read z) :=
  Pasting.TrivialFibration.of_bijective (s.one z) (s.onto z)

abbrev Fix (z : (Site.space I X).obj 0) := (fibre (Site.evaluate X I) z).toSimp

def project (z : (Site.space I X).obj 0) :
    Map (Fix z) (Room X x (s.start z) (s.stop z)) :=
  (onFibre (Site.evaluate X J) (Site.select X s.old) z).thenMap (s.read z)

theorem project_trivial (g : Exact X J (full _)) (z : (Site.space I X).obj 0) :
    TrivialFibration (s.project z) :=
  Pasting.TrivialFibration.seq (fun i => Pasting.Lifting.lift_fibre
    (g.evaluate_trivial i) (Site.select X s.old) z) (s.trivial z)

end Slot

end Param
end Action
end
end Outer

end Positive
end WeakUnits.Theta
