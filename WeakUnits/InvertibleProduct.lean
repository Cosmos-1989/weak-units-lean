module
public import WeakUnits.TwoOfSix
public import WeakUnits.EquivalenceComponents

@[expose] public section

/-! # Two-out-of-three for invertible arrows in a Segal diagram -/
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

variable {f g h i j l r : (arr X).obj 0}

theorem undo_second (d : A.Good S.wreathSystem)
    (p : Tri X f g i) (e : Inverse A g h) (v : Tri X i h j) : Same A j f := by
  have k : Binary A := d.spinal _
  obtain ⟨q,t,s⟩ := e.left
  obtain ⟨a,u⟩ := k.exists_tri ((composable p).trans (triangle_dom t).symm)
  exact (assoc d p t v u).trans (k.right u
    (s.trans (Rel.of_eq (congrArg (one X).app (composable p).symm))))

theorem undo_first (d : A.Good S.wreathSystem)
    (p : Tri X f g i) (e : Inverse A f h) (v : Tri X h i j) : Same A j g := by
  have k : Binary A := d.spinal _
  obtain ⟨q,t,s⟩ := e.right
  obtain ⟨a,u⟩ := k.exists_tri ((triangle_cod t).trans (composable p))
  exact (assoc d t p u v).symm.trans (k.left u
    (s.trans (Rel.of_eq (congrArg (one X).app (e.forward.symm.trans (composable p))))))

theorem composites_cancel (d : A.Good S.wreathSystem) (p : Tri X f g i)
    (e : Inverse A f l) (b : Inverse A g r) (q : Tri X r l j) : Cancels A i j := by
  have k : Binary A := d.spinal _
  obtain ⟨a,t⟩ := k.exists_tri ((triangle_cod p).trans b.forward)
  obtain ⟨v,m⟩ := k.exists_tri ((triangle_cod t).trans (composable q))
  obtain ⟨w,n⟩ := k.exists_tri ((composable t).trans (triangle_dom q).symm)
  obtain ⟨z,c,s⟩ := e.left
  exact ⟨w,n,(assoc d t q m n).symm.trans
    ((k.compose m c (undo_second d p b t) (.refl _)).trans
      (s.trans (Rel.of_eq (congrArg (one X).app (triangle_dom p).symm))))⟩

theorem reverse (e : Inverse A f g) : Inverse A g f :=
  ⟨e.backward,e.forward,e.right,e.left⟩

theorem is_product (d : A.Good S.wreathSystem) (p : Tri X f g i)
    (a : Invertible A f) (b : Invertible A g) : Invertible A i := by
  obtain ⟨l,e⟩ := a
  obtain ⟨r,w⟩ := b
  have k : Binary A := d.spinal _
  obtain ⟨j,q⟩ := k.exists_tri (w.backward.trans ((composable p).symm.trans e.forward))
  exact ⟨j,(triangle_cod p).trans (w.forward.trans (triangle_dom q).symm),
    (triangle_cod q).trans (e.backward.trans (triangle_dom p).symm),
    composites_cancel d p e w q,composites_cancel d q (reverse w) (reverse e) p⟩

theorem is_second (d : A.Good S.wreathSystem) (p : Tri X f g i)
    (a : Invertible A f) (b : Invertible A i) : Invertible A g := by
  obtain ⟨l,e⟩ := a
  have k : Binary A := d.spinal _
  obtain ⟨j,q⟩ := k.exists_tri (e.backward.trans (triangle_dom p).symm)
  exact (Invertible.components k (d.endpoints C.pt) (undo_first d p e q).components).mp
    (is_product d q ⟨_,reverse e⟩ b)

theorem is_first (d : A.Good S.wreathSystem) (p : Tri X f g i)
    (a : Invertible A g) (b : Invertible A i) : Invertible A f := by
  obtain ⟨l,e⟩ := a
  have k : Binary A := d.spinal _
  obtain ⟨j,q⟩ := k.exists_tri ((triangle_cod p).trans e.forward)
  exact (Invertible.components k (d.endpoints C.pt) (undo_second d p e q).components).mp
    (is_product d q b ⟨_,reverse e⟩)
end Action
end
end Outer

end Positive
end WeakUnits.Theta
