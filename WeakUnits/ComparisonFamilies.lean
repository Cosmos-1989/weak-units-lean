module
public import WeakUnits.HomotopyChange

@[expose] public section

/-! # Mutually inverse families on complete n-fold diagrams -/

namespace WeakUnits.Theta.Positive
open Ordinary (Relative RelFun Zigzag)
open Rect.Multi (diagrams)
open Pasting (HEquiv)
noncomputable section
universe i j
variable {C : Cat} {P : Pre C → Prop} {I : Relative.{i,j}}

/-- One comparison in either direction, with both composites homotopic
to the identity as transformations of presheaves. -/
theorem HomotopyChange.both {u v : RelFun I (diagrams P)}
    (k : ∀ T, P T → InjectiveFibrant T) (d : Zigzag u v) :
    ∃ (p : HomotopyChange (P := P) v.toFun u.toFun)
      (q : HomotopyChange (P := P) u.toFun v.toFun),
      (∀ a, Related ((p.val a).thenMap (q.val a)) (Transform.id _)) ∧
      (∀ a, Related ((q.val a).thenMap (p.val a)) (Transform.id _)) := by
  obtain ⟨q⟩ := flatten k d
  obtain ⟨p,e,h⟩ := q.inverse k
  exact ⟨p,q,h,e⟩

namespace Rect.Direct
variable {n : Nat}

abbrev admits (n : Nat) (T : Pre (product n)) := Iterated n T ∧ TopDiscrete n T

def forgetTest (n : Nat) : RelFun (models n) (diagrams (admits n)) where
  obj x := x
  map f := f
  one _ := rfl
  mul _ _ := rfl
  weak {X Y} f := (weak_iff (X := X) (Y := Y) f).mp

theorem families {M : RelFun (models n) (models n)}
    (h : Zigzag (.identity _) M) :
    ∃ (p : HomotopyChange (P := admits n) M.toFun (RelFun.identity (models n)).toFun)
      (q : HomotopyChange (P := admits n) (RelFun.identity (models n)).toFun M.toFun),
      (∀ a, Related ((p.val a).thenMap (q.val a)) (Transform.id _)) ∧
      (∀ a, Related ((q.val a).thenMap (p.val a)) (Transform.id _)) :=
  HomotopyChange.both (fun T t => injective (n := n) (U := ⟨T,t⟩)) (h.post (forgetTest n))

end Rect.Direct

end
end WeakUnits.Theta.Positive
