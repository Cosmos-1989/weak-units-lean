module
public import WeakUnits.SkeletonLifts
public import WeakUnits.DiscreteRestriction

@[expose] public section

/-! # Injective fibrancy of the full diagram of fixed boundary labellings -/

namespace WeakUnits.Theta.Basis
open Site SmallObject
open Pasting (HEquiv WeakMap TrivialFibration)
noncomputable section
variable {C D : Cat} {S : Support C} {d : Height S} {H : Reduction C D}
  {A B X Y Z : Pre C} {x : C.Obj} {n : Nat}

theorem fixed_lifts (b : Basis d H) (k : InjectiveFibrant X) (a : Transform Y X)
    (u : Transform A B) (m : Mono u) (w : ∀ x, WeakMap (u.val x)) :
    Lifts u (d.skeleton a) := by
  intro f g e
  have q : (f.thenMap (d.forget a)).thenMap (d.unit X) = u.thenMap (g.thenMap (d.map a)) :=
    (congrArg (fun z => f.thenMap z) (d.fixed_square a)).trans
      (congrArg (fun z => z.thenMap (d.map a)) e)
  obtain ⟨p,l,r⟩ := unit_lifts b k u m w (f.thenMap (d.forget a)) (g.thenMap (d.map a)) q
  exact ⟨pullback.lift _ _ _ _ r,pullback.joint _ _ l e.symm,rfl⟩

theorem fixed_injective (b : Basis d H) (k : InjectiveFibrant X)
    (l : InjectiveFibrant (Y.pull H.i)) (a : Transform Y X) :
    InjectiveFibrant (d.fixed a) := by
  apply (Pasting.injective_iff _).mp
  intro A B u m w f
  obtain ⟨g,e⟩ := (Pasting.injective_iff _).mpr (right_injective b l) u m w
    (f.thenMap (d.skeleton a))
  obtain ⟨p,r,_⟩ := fixed_lifts b k a u m w f g e.symm
  exact ⟨p,r⟩

theorem fixed_segal_fibrant (b : Basis d H) (k : SegalFibrant S X)
    (l : SegalFibrant S Y) (a : Transform Y X) :
    SegalFibrant S (d.fixed a) :=
  ⟨fixed_injective b k.injective (H.restrict_injective l.injective) a,
    fun x => (exact_mapping _).mp (b.fixed_segal a
      (cylinders_of_retracts (Moving.of_injective k.injective)) k.locality
      (cylinders_of_retracts (Moving.of_injective l.injective)) l.locality x)⟩

variable {m : Nat} {N : SetPre (theta m)} {T : Pre (theta (m+1))}

theorem assigned_injective (a : Transform N.const (T.pull (Reduction.top m).i))
    (k : InjectiveFibrant T) : InjectiveFibrant (assigned a) :=
  fixed_injective (thetaBasis m) k
    ((Reduction.top m).restrict_injective (DiscreteTarget.fibrant (N.pull (Reduction.top m).r)))
    ((Reduction.top m).extend a)

theorem assigned_fibrant (a : Transform N.const (T.pull (Reduction.top m).i))
    (s : StrictSegal (Support.thetaSystem m) N)
    (k : SegalFibrant (Support.thetaSystem (m+1)) T) :
    SegalFibrant (Support.thetaSystem (m+1)) (assigned a) :=
  ⟨assigned_injective a k.injective,fun x => (exact_mapping _).mp (assigned_segal a s k x)⟩

end
end WeakUnits.Theta.Basis
