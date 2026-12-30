module
public import WeakUnits.PathSpanCone

@[expose] public section

/-! # A simultaneous extension of the joining path with both endpoints fixed -/
namespace WeakUnits.Theta.Positive.CommonSpan
open Site SmallObject
open Pasting
open Direct.LabelPath (paths endAt)
noncomputable section
variable {C : Cat} {X Y Z T D : Pre C} {f : Transform X Z} {g : Transform Y Z}
open Arc (atEnd lift_ends)

theorem endpoint (w : Transform T (paths Z)) (j : Fin 2) :
    atEnd (X := T.maps Z) (Cotensor.evaluate w) j = (w.thenMap (endAt Z j)).plain := rfl

theorem extend_path {i : Transform D T} (h : TrivialFibration (i.into Z))
    (w : Transform D (paths Z)) (a b : Transform T Z)
    (l : i.thenMap a = w.thenMap (endAt Z 0))
    (r : i.thenMap b = w.thenMap (endAt Z 1)) :
    ∃ v : Transform T (paths Z), i.thenMap v = w ∧
      a = v.thenMap (endAt Z 0) ∧ b = v.thenMap (endAt Z 1) := by
  let E : Fin 2 → (T.maps Z).obj 0 := fun j => if j = 0 then a.plain else b.plain
  have p (j : Fin 2) :
      (i.into Z).app (E j) = atEnd (X := D.maps Z) (Cotensor.evaluate w) j := by
    rw [endpoint]
    have t : j = 0 ∨ j = 1 := by omega
    rcases t with rfl|rfl
    · exact congrArg Transform.plain l
    exact congrArg Transform.plain r
  obtain ⟨v,e,q⟩ := lift_ends h E _ p
  refine ⟨Cotensor.transpose v,?_,?_,?_⟩
  · apply Eq.trans _ (Cotensor.left w)
    rw [← q]
    exact Transform.ext fun x _ t => Map.ext fun z =>
      congrArg (fun y => (v.val x).app (y,z.1)) ((i.val x).natural z.2 t).symm
  · have j := endpoint (Cotensor.transpose v) 0
    have k := congrArg (fun t : (T.maps Z).obj 1 => atEnd t 0)
      (Cotensor.right (K := simplex 1) v)
    exact congrArg Transform.forget ((e 0).symm.trans (k.symm.trans j))
  have j := endpoint (Cotensor.transpose v) 1
  have k := congrArg (fun t : (T.maps Z).obj 1 => atEnd t 1)
    (Cotensor.right (K := simplex 1) v)
  exact congrArg Transform.forget ((e 1).symm.trans (k.symm.trans j))

end
end WeakUnits.Theta.Positive.CommonSpan
