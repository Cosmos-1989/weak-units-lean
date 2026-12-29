module
public import Geometry.TupleNaturalComparison

@[expose] public section

/-! # Transport of the fixed and derived fibres under equivalences of inputs -/
namespace WeakUnits.Geometry.Sites.InnerTuples
open CategoryTheory Opposite Limits
open scoped Simplicial
noncomputable section
open Theta Theta.Site Theta.Positive Theta.Positive.Rect
open Prolong.Full.InnerIndex (lane laneMap move move_id move_comp move_natural)
open Theta.Positive.Unital.Ordinal (atVertex)
variable {I : Theta.Cat}
namespace Index
variable {x y z : Index I} {U V : Full (delta I)} {l m n : ℕ}

abbrev push (x : Index I) (f : x.base ⟶ U) : Index I :=
  ⟨U,x.len,Tuple.send (readMap f) x.points⟩

def lift (x : Index I) (f : x.base ⟶ U) : x ⟶ push x f :=
  Map.mk f (Pasting.Arrow.ident _) (fun _ => rfl)

theorem on_input (x : Index I) (f : x.base ⟶ U) :
    onFibre (lift x f) = transform (Tuple.induced (readMap f) x.points) := by
  apply ext_strict
  rw [onFibre_forget]
  change forget x ≫ (restrict x.base (Pasting.Arrow.ident x.len) ≫ transport f x.len) = _
  rw [restrict_id,Category.id_comp]
  rfl

theorem fixed_weak (x : Index I) (f : x.base ⟶ U) (h : Fibrant x.base) (k : Fibrant U)
    (w : pointwise _ f) : pointwise I (onFibre (lift x f)) := by
  rw [on_input]
  exact (pointwise_fibrant _ (fixed_fibrant x.base x.points h)
    (fixed_fibrant U _ k)).mpr
      (Tuple.induced_equiv (readMap f) ((fibrant_iff _).mp h) ((fibrant_iff _).mp k)
        ((pointwise_fibrant f h k).mp w) x.points)

theorem derived_weak (f : x ⟶ y) (h : Fibrant x.base) (k : Fibrant y.base)
    (w : pointwise I (onFibre f)) : pointwise I (onDerived f) := by
  have a : pointwise I (component x) := (comparison_weak x h).1
  have b : pointwise I (component y) := (comparison_weak y k).1
  have c := MarkedCompletion.Families.pointwise_comp w b
  rw [natural] at c
  intro t
  exact (Small.weak_iff _).mpr (Pasting.KanTest.cancel_left ((Small.weak_iff _).mp (a t))
    ((Small.weak_iff _).mp (c t)))

theorem both (x : Index I) (f : x.base ⟶ U) (h : Fibrant x.base) (k : Fibrant U)
    (w : pointwise _ f) :
    pointwise I (onFibre (lift x f)) ∧ pointwise I (onDerived (lift x f)) :=
  ⟨fixed_weak x f h k w,derived_weak _ h k (fixed_weak x f h k w)⟩

end Index
end
end WeakUnits.Geometry.Sites.InnerTuples
