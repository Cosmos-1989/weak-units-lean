module
public import WeakUnits.HorizontalTensor

@[expose] public section

/-! # Disjoint attachment of the new horizontal simplices with all inner parameters -/
namespace WeakUnits.Rezk.Kan
open Tamsamani Transfer
noncomputable section
open Classical
universe u v w z
variable {n m k l : Nat} {p q r : Shape n}
namespace Rows
variable {a b c d : Nat}
variable {B : Space.{0} (n+1)} {X : Space.{v} (n+1)} {Y : Space.{w} (n+1)}
    {f : Hom X Y} {U : Part B}

def Lower (U : Part B) (m : Nat) : Prop :=
  ∀ {d : Nat}, d < m → ∀ {p k} (x : (layer B d).pt p k), U.has x

def slice (U : Part B) (m : Nat) : Part (layer B m) where
  has x := U.has x
  stable b s _ h := U.stable (join (Delta.ident m) b) s h

def cover (B : Space.{0} (n+1)) (m : Nat) : Hom (tensor m (layer B m)) B :=
  realize (Hom.id _)

theorem Lower.onto (h : Lower U m) {x : (layer B m).pt p k} {u : Delta a m}
    (t : ¬ U.has ((act B u).app x)) : Onto u := by
  apply Classical.byContradiction
  intro z
  obtain ⟨d,l,g,j,_,rfl⟩ := factor z
  exact t ((act_comp B g j x) ▸ U.stable (join g (Op.ident p))
    (Delta.ident k) (h l ((act B j).app x)))

theorem Lower.old (h : Lower U m) {q : Shape (n+1)}
    (z : (tensor m (layer B m)).pt q k) :
    U.has ((cover B m).app z) ↔ (frame m (slice U m)).has z := by
  rcases z with ⟨u,x⟩
  change U.has ((act B u).app x) ↔ ¬ Onto u ∨ U.has x
  constructor
  · intro y
    by_cases t : Onto u
    · obtain ⟨s,e,_⟩ := Onto.split t 0
      refine Or.inr ?_
      have v : U.has ((act B s).app ((act B u).app x)) :=
        U.stable (join s (Op.ident _)) (Delta.ident _) y
      rw [act_comp,e,act_id] at v
      exact v
    exact Or.inl t
  rintro (t|v)
  · exact Classical.byContradiction fun d => t (h.onto d)
  exact U.stable (join u (Op.ident _)) (Delta.ident _) v

theorem Lower.unique (h : Lower U m) {q : Shape (n+1)}
    {z y : (tensor m (layer B m)).pt q k}
    (w : ¬ U.has ((cover B m).app z)) (e : (cover B m).app z = (cover B m).app y) :
    z = y := by
  rcases z with ⟨u,x⟩
  rcases y with ⟨v,y⟩
  change (act B u).app x = (act B v).app y at e
  change ¬ U.has ((act B u).app x) at w
  have hu := h.onto w
  have kx : ¬ U.has x := fun d => w (U.stable (join u (Op.ident _)) (Delta.ident _) d)
  have t (s : Delta m q.1) (ds : s.comp u = Delta.ident m) :
      (act B (s.comp v)).app y = x := by
    rw [← act_comp,← e,act_comp,ds,act_id]
  have j (s : Delta m q.1) (ds : s.comp u = Delta.ident m) : s.comp v = Delta.ident m :=
    Onto.ident (h.onto (fun d => kx ((t s ds) ▸ d)))
  obtain ⟨s,g,_⟩ := Onto.split hu 0
  have k := t s g
  rw [j s g,act_id] at k
  refine Prod.ext (Delta.ext ?_) k.symm
  intro i
  obtain ⟨s,g,r⟩ := Onto.split hu i
  have z : v.app (s.app (u.app i)) = u.app i := congrArg (fun a => Delta.app a (u.app i)) (j s g)
  rw [r] at z
  exact z.symm

end Rows

end
end WeakUnits.Rezk.Kan
