module
public import WeakUnits.StrictHom

@[expose] public section

/-! # Reflecting membership in fixed-boundary subpresheaves along restrictions -/
namespace WeakUnits.Theta.Strings
open Site Collapse.Wreath
open Pasting (Arrow)
variable {C : Cat} {S : Support C} {x y z : C.Obj} {X Y Z : Shape C}
    {m n : Nat} {K L : SetPre (wreath C)}

structure Closed {B : Cat} {P Q : SetPre B} (f : NatMap P Q) : Prop where
  one : ∀ x, Function.Injective (@f.app x)
  lift : ∀ {x y} (r : B.hom x y) (t : Q.obj y) (u : P.obj x),
    f.app u = Q.res r t → ∃ v : P.obj y, f.app v = t

namespace Closed

theorem identity (K : SetPre C) : Closed (NatMap.mk (Y := K) (X := K) id (fun _ _ => rfl)) :=
  ⟨fun _ _ _ e => e,fun _ t _ _ => ⟨t,rfl⟩⟩

variable {f : NatMap K L} (h : Closed f)

noncomputable def includeHom (f : NatMap K L) (a b : K.obj (pt C)) :
    NatMap (between K a b) (homs L) :=
  (arrows K a b).embed.seq (f.pull (suspension C))

theorem sides {a b : K.obj (pt C)} (p : (between K a b).obj x) :
    src L ((includeHom f a b).app p) = f.app a ∧ dst L ((includeHom f a b).app p) = f.app b :=
  ⟨(f.natural _ _).symm.trans (congrArg f.app p.property.1),
    (f.natural _ _).symm.trans (congrArg f.app p.property.2)⟩

include h

theorem hom_onto {a b : K.obj (pt C)} {t : (homs L).obj x}
    (u : src L t = f.app a) (v : dst L t = f.app b) :
    ∃ p : (between K a b).obj x, (includeHom f a b).app p = t := by
  obtain ⟨p,rfl⟩ := h.lift (source x) t a u.symm
  exact ⟨⟨p,h.one _ ((f.natural _ _).trans u),h.one _ ((f.natural _ _).trans v)⟩,rfl⟩

theorem inner (a b : K.obj (pt C)) : Closed (includeHom f a b) := by
  refine ⟨fun _ _ _ e => Subtype.ext (h.one _ e),?_⟩
  intro x y r t u e
  obtain ⟨l,k⟩ := sides (f := f) u
  rw [e,src_res] at l
  rw [e,dst_res] at k
  exact h.hom_onto l k

end Closed
end WeakUnits.Theta.Strings
