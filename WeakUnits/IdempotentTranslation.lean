module
public import WeakUnits.ArrowAssociator

@[expose] public section

/-! # An idempotent with a surjective left translation on components acts as the identity -/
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

theorem eval_vertex (e : Vertex X a b) (t : (P.obj C.pt).obj 0) :
    (input (byVertex e P) C.pt).app t = e.val := by
  let T := hom X a b
  have h : (T.act (C.last C.pt)).app e = e :=
    (congrArg (fun f => (T.act f).app e) (C.unique (C.unit _)).symm).trans (T.ident _)
  exact congrArg Subtype.val (((T.obj C.pt).constant_zero _).trans h)

theorem has_right_inverse (A : Boundary (restrict W.step X) Z) (e : Vertex X a a)
    (q : HEquiv ((leftOutput e a).val C.pt)) :
    ∃ v : Vertex X a a, ∃ w : Vertex X a a,
      Tri X e.val v.val w.val ∧ Same A w.val (unit a).val := by
  obtain ⟨t,k⟩ := q.onto (unit a)
  exact ⟨t.entry,_,⟨t.shape,t.left.trans (eval_vertex _ _),t.right,rfl⟩,
    rel_of_equal (u := ((leftOutput e a).val C.pt).app t) k⟩

def Idempotent (A : Boundary (restrict W.step X) Z) (e : Vertex X a a) :=
  ∃ r, Tri X e.val e.val r ∧ Same A r e.val

theorem id_of_left (d : A.Good S.wreathSystem) {e : Vertex X a a}
    (p : Idempotent A e) (q : HEquiv ((leftOutput e a).val C.pt)) :
    Same A e.val (unit a).val := by
  have k : Binary A := d.spinal _
  obtain ⟨r,t,u⟩ := p
  obtain ⟨v,w,h,m⟩ := has_right_inverse A e q
  obtain ⟨z,l⟩ := k.exists_tri ((same_ends u).2.trans (composable h))
  obtain ⟨y,j⟩ := k.exists_tri ((vertex_dst e).trans (vertex_src w).symm)
  have b := k.right j (m.trans (Rel.of_eq (congrArg (one X).app (vertex_dst e).symm)))
  exact b.symm.trans ((assoc d t h l j).symm.trans
    ((k.compose l h u (.refl _)).trans m))

structure QuasiUnit (A : Boundary (restrict W.step X) Z) (e : Vertex X a a) : Prop where
  square : Idempotent A e
  left : ∀ b, Equiv (leftOutput e b)
  right : ∀ b, Equiv (rightOutput b e)

theorem criterion (d : A.Good S.wreathSystem) (e : Vertex X a a) :
    QuasiUnit A e ↔ Same A e.val (unit a).val := by
  refine ⟨fun k => id_of_left d k.square (k.left a C.pt),?_⟩
  intro k
  have h : Binary A := d.spinal _
  obtain ⟨r,t⟩ := h.exists_tri ((vertex_dst e).trans (vertex_src e).symm)
  exact ⟨⟨r,t,h.left t (k.trans (Rel.of_eq (congrArg (one X).app (vertex_src e).symm)))⟩,
    fun b => (translations d k b).1.isEquiv,fun b => (translations d k b).2.isEquiv⟩
end Action
end
end Outer

end Positive
end WeakUnits.Theta
