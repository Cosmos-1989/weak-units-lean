module
public import WeakUnits.FrameRestrictions

@[expose] public section

/-! # A condition on the vertices of a relative lifting problem -/
namespace WeakUnits.Theta
open Site

open Pasting (Arrow Simp Map simplex)
variable {C : Cat} {X Y Z T : Pre C} {K L M : Simp} {x y : C.Obj} {n m k : Nat}

namespace Positive
open Strings Collapse.Wreath
variable {D : Cat} {W : Wide C} {V : Wide D} {F : Index V W}

variable {P Q R G H : Space W}
open Pasting (KanFibration TrivialFibration KanObject HEquiv Homotopic Homotopy)

namespace Entire
noncomputable section
open SmallObject

namespace Frame
open Pasting (PartialMap Sub val_eq)
variable {A B : Sub K} {U V : Sub L}

variable {D : Simp}
def FullOnVertices (E : Sub D) : Prop :=
  ∀ {n} (t : D.obj n) (u : Arrow 0 n), E.has (D.act u t) → E.has t

theorem by_vertices {E : Sub D} (h : FullOnVertices E) (a : PartialMap U D)
    (k : ∀ t : L.obj 0, ∀ v, E.has (a.val t v)) : Lands E a := by
  intro n t v
  let f : Arrow 0 n := Arrow.pick 0
  exact h _ f ((a.natural f t v) ▸ k _ _)

theorem total_vertex (s : PartialMap U ((Y.tensor A.toSimp).maps T)) (t : K.obj 0)
    (k : A.has t) (z : L.obj 0) (h : U.has z) :
    (total s).val (t,z) ⟨k,h⟩ =
      (Tensor.curry (Transform.forget (s.val z h))).val t k := by
  apply Transform.ext
  intro x m a
  have l := s.natural a.2 z h
  exact (apply_eq l (x := x) (n := m) ((a.1,⟨_,A.stable a.2 k⟩),Arrow.ident m)).trans
    (congrArg (fun u => ((s.val z h).val x).app (m := m)
      ((a.1,⟨_,A.stable a.2 k⟩),u)) (Arrow.ext fun i hi =>
        Nat.eq_zero_of_le_zero (a.2.bound i hi)))

variable (a : Transform X Y) (u : Pasting.Below A B)

def Condition (E : Sub (Y.maps T)) (g : Transform (object a u.embed) T) :=
  ∀ t : K.obj 0, ∀ h : A.has t,
    E.has ((Tensor.curry ((edge a u.embed).thenMap g)).val t h)

def based (g : Transform (object a u.embed) Z) : Test C :=
  ⟨_,_,Cobase.right (incl a u.embed) g,Cobase.mono _ _ (mono _ _)⟩

theorem conditioned {E : Sub (Y.maps T)} (h : FullOnVertices E)
    (v : ∀ t : K.obj 0, B.has t → A.has t)
    (g : Transform (object a u.embed) Z)
    (b : ∀ s : Transform Z T, Condition a u E (g.thenMap s))
    (k : TrivialFibration (E.incl.thenMap (a.into T))) :
    TrivialFibration ((based a u g).inc.into T) := by
  apply Cobase.trivial
  intro L U V i s t e
  let q := (t.post (g.into T)).post ((edge a u.embed).into T)
  have f : Lands E (total q) := by
    apply by_vertices h
    rintro ⟨x,y⟩ ⟨w,z⟩
    rw [total_vertex]
    exact b (Transform.forget (t.val y z)) x w
  refine relative a u E k i s _ e (by_vertices h _ ?_) f
  rintro ⟨x,y⟩ ⟨w,z⟩
  have r : s.post ((Y.vary u.embed).into T) = q.restr i :=
    congrArg (fun j => j.post ((edge a u.embed).into T)) e
  have l : (total s).restr (west u U) = (total q).restr (south A i) := congrArg total r
  exact (val_eq l (x,y) ⟨v x w,z⟩).symm ▸ f _ _

end Frame

end
end Entire
end Positive
end WeakUnits.Theta
