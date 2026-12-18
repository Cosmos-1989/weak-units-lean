module
public import WeakUnits.TwoEndedLift
public import WeakUnits.LiftEdge

@[expose] public section

/-! # Uniqueness in a fixed fibre via relative homotopy lifting -/
namespace WeakUnits.Pasting
open Theta (times)
open Cylinder (const)
variable {K L X Y Z : Simp} {U V W : Sub K} {n m k : Nat}

variable {A B C D : Simp}
open Theta.Site (simplexMap)

namespace Arc
variable {p : Map X Y} {a b c : X.obj 0} {u v : X.obj 1} {i : Fin 2}

open Track

def onSub (f : Map K X) (V : Sub K) : PartialMap V X :=
  ⟨fun t _ => f.app t,fun u t _ => f.natural u t⟩

theorem at_fixed {f g : Map K X} (s : PartialMap (line V) X)
    (e : along s 0 = onSub f V) (h : along s 1 = onSub g V)
    (base : s.post p = cylinder (onSub (f.thenMap p) V)) (v : K.obj 0)
    (l : V.has v) : Rel p (f.app v) (g.app v) := by
  let z := K.constant v 1
  have w : V.has z := V.stable _ l
  let u := s.val (m := 1) (z,Arrow.ident 1) w
  have b (i) : atEnd u i = (along s i).val v l := by
    refine (s.natural (const i 0) (z,Arrow.ident 1) w).symm.trans ?_
    exact (along s i).val_eq _ _ (constant v i)
  refine Rel.step (u := u) ?_ ((b 0).trans (val_eq e _ _)) ((b 1).trans (val_eq h _ _))
  exact ⟨_,(val_eq base (z,Arrow.ident 1) w).trans ((f.thenMap p).natural (Arrow.drop 1) v)⟩

theorem same_lift (k : KanFibration p) (f g : Map K X) (u : Below U V)
    (w : Vertical.Anodyne (inside U V))
    (l : ∀ {n} (s : K.obj n), U.has s → f.app s = g.app s)
    (r : ∀ {n} (s : K.obj n), V.has s → p.app (f.app s) = p.app (g.app s))
    (v : K.obj 0) (h : V.has v) : Rel p (f.app v) (g.app v) := by
  obtain ⟨s,_,e,d,b⟩ := lift_both k u w (cylinder (onSub f U)) (onSub f V)
    (onSub g V) (cylinder (onSub (f.thenMap p) V)) rfl
    (PartialMap.ext fun x t => l x t) rfl rfl (PartialMap.ext fun x t => (r x t).symm)
  exact at_fixed s e d b v h

theorem same_fibre (k : TrivialFibration p) (h : p.app a = p.app b) : Rel p a b := by
  let I := simplex 1
  let s : PartialMap (full I) Y := ⟨fun _ _ => Y.constant (p.app a) _,
    fun u _ _ => (Y.constant_natural _ u).symm⟩
  let t : PartialMap (ends) X :=
    ⟨fun v _ => X.constant (if Arrow.first v = 0 then a else b) _,by
      rintro m n f v (e|e)
      · subst v
        exact (X.constant_natural a f).symm
      · subst v
        exact (X.constant_natural b f).symm⟩
  have eq : t.post p = s.restr (fun _ _ => trivial) := by
    apply PartialMap.ext
    rintro n v (e|e)
    · subst v
      exact p.natural (Arrow.drop n) a
    subst v
    exact (p.natural (Arrow.drop n) b).trans (congrArg (fun z => Y.constant z n) h.symm)
  obtain ⟨q,l,r⟩ := k (fun _ _ => trivial) _ _ eq
  let u := q.val (m := 1) (Arrow.ident 1) trivial
  have atEdge (i) (w : ends.has (const i 0)) : atEnd u i = t.val (const i 0) w :=
    (q.natural (const i 0) (Arrow.ident 1) trivial).symm.trans (val_eq l _ _)
  exact Rel.step (u := u) ⟨p.app a,val_eq r _ _⟩
    ((atEdge 0 (.inl rfl)).trans (X.constant_zero _)) ((atEdge 1 (.inr rfl)).trans (X.constant_zero _))

end Arc
end WeakUnits.Pasting
