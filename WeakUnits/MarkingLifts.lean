module
public import WeakUnits.EndpointMotion

@[expose] public section

/-! # Parametric extension of marked data over a complete degeneracy -/
namespace WeakUnits.Pasting
open Theta (times)
open Cylinder (const)
variable {K L X Y Z : Simp} {U V W : Sub K} {n m k : Nat}

open Track
namespace CompleteMap
variable {d : Map Y X} (D : CompleteMap d)

include D in
/-- A map landing in the components of identities admits an extension of
any prescribed deformation to identities, over every subobject. -/
theorem lift (k : KanObject X) (u : Below U V) (p : PartialMap (line U) X)
    (a : PartialMap U Y) (b : PartialMap V X) (l : along p 0 = b.restr u) (r : along p 1 = a.post d)
    (h : ∀ {n} (t : K.obj n) (v : V.has t), d.saturation.has (b.val t v)) :
    ∃ (s : PartialMap (line V) X) (c : PartialMap V Y),
      s.restr (mono u) = p ∧ c.restr u = a ∧ along s 0 = b ∧ along s 1 = c.post d := by
  obtain ⟨H⟩ := D.deforms k
  obtain ⟨q,e,q0⟩ := extend k u p b l
  let z := along q 1
  have v {n} (t : K.obj n) (w : V.has t) : d.saturation.has (z.val t w) :=
    Track.sat q t w (by rw [q0]; exact h _ _) (const 1 _)
  have eq {n} (t : K.obj n) (w : U.has t) :
      z.val t (u t w) = d.app (a.val t w) :=
    (val_eq e (t,const 1 _) w).trans (val_eq r t w)
  have stay : Stationary u q (H.motion z v) :=
    fun t w s => H.constant_motion _ _ t _ s ⟨_,(eq t w).symm⟩
  obtain ⟨s,j,m,f⟩ := move_end u q (H.motion z v) k stay (H.start_motion z v)
  exact ⟨s,z.post D.back,j.trans e,PartialMap.ext fun t w =>
    (congrArg D.back.app (eq t w)).trans (D.retract _),m.trans q0,f.trans (H.end_motion z v)⟩

end CompleteMap

theorem marked_start (d : Map Y X) (p : PartialMap (line U) X)
    (a : PartialMap U Y) (r : along p 1 = a.post d)
    (t : K.obj n) (h : U.has t) : d.saturation.has ((along p 0).val t h) :=
  ⟨Y.quotient.app (a.val t h), (d.quotient_natural _).symm.trans
    ((congrArg X.quotient.app (val_eq r t h).symm).trans (Track.at_start p t h (const 1 n)))⟩

end WeakUnits.Pasting
