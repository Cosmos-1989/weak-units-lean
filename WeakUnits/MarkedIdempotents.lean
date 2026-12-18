module
public import WeakUnits.LabelledTranslations

@[expose] public section

/-! # A marked idempotent is the identity class in the actual fixed hom fibre -/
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

theorem saturated {u : (arr X).obj 0} (h : Same A u ((one X).app a)) :
    (one X).saturation.has u := by
  obtain ⟨v,e⟩ := (one X).sat a
  exact ⟨v,e.trans (((arr X).quotient_zero _).trans
    (h.components.symm.trans ((arr X).quotient_zero _).symm))⟩

theorem invertible_idempotent (d : A.Good S.wreathSystem) {e : Vertex X a a}
    (p : Idempotent A e) (q : Invertible A e.val) :
    Same A e.val (unit a).val := by
  have k : Binary A := d.spinal _
  obtain ⟨r,t,u⟩ := p
  obtain ⟨v,w⟩ := q
  obtain ⟨f,h,m⟩ := w.left
  obtain ⟨z,l⟩ := k.exists_tri ((same_ends u).2.trans (composable h))
  have eq := (vertex_dst e).trans (vertex_src e).symm
  obtain ⟨y,j⟩ := k.exists_tri (eq.trans ((same_ends m).1.trans (dom_one _)).symm)
  have b := k.right j (m.trans (Rel.of_eq (congrArg (one X).app eq.symm)))
  exact b.symm.trans ((assoc d t h l j).symm.trans
    ((k.compose l h u (.refl _)).trans (m.trans (Rel.of_eq (congrArg (one X).app (vertex_src e))))))

theorem marked_idempotent (d : A.Good S.wreathSystem) {e : Vertex X a a}
    (p : Idempotent A e) : (one X).saturation.has e.val ↔ Same A e.val (unit a).val :=
  ⟨fun h => invertible_idempotent d p
    (Invertible.of_saturated (d.spinal _) (d.endpoints _) h),saturated⟩
end Action
end
end Outer

end Positive
end WeakUnits.Theta
