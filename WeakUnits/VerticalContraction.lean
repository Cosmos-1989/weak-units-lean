module
public import WeakUnits.LiftSquare

@[expose] public section

/-! # A section of a Kan fibration and a homotopy inverse give a fibrewise contraction -/
namespace WeakUnits.Pasting
open Theta (times)
open Cylinder (const)
variable {K L X Y Z : Simp} {U V W : Sub K} {n m k : Nat}

namespace KanFibration
open Track
variable {p : Map X Y} {a b c : Map K Y} {s : Map Y X}

variable {f g : Map K X}
    (r : ∀ {n} (y : Y.obj n), p.app (s.app y) = y)

include r in
theorem carry (k : KanFibration p) (H : Map (slab K) X) (i j : Fin 2)
    (b : ∀ {n} (x : K.obj n), H.app (x,const i n) = f.app x)
    (e : ∀ {n} (x : K.obj n), H.app (x,const j n) = g.app x)
    (d : ContractibleAt p s f) : ContractibleAt p s g := by
  obtain ⟨L,y⟩ := d
  let u : Below (sides K) (full _) := fun _ _ => trivial
  let l : PartialMap (full (slab K)) X :=
    ⟨fun x _ => L.run x.1 x.2,fun v x _ => L.natural v x.1 x.2⟩
  have a : along (sideSquare p s H) i = l.restr u := by
    apply PartialMap.ext
    rintro n ⟨x,t⟩ (⟨_,w⟩|⟨_,w⟩)
    · change t = const 0 n at w
      subst t
      exact (atLeft p s H x _).trans
        ((congrArg (p.thenMap s).app (b x)).trans (L.start x).symm)
    change t = const 1 n at w
    subst t
    exact (atRight p s H x _).trans ((b x).trans (L.finish x).symm)
  have h : l.post p = along (floor p H) i :=
    PartialMap.ext fun x _ => (y x.1 x.2).trans (congrArg p.app (b _).symm)
  obtain ⟨w,m,_,v⟩ := Track.lift k u i _ _ _ a (sides_over p s r H) h
  refine ⟨⟨fun x t => w.val ((x,t),const j _) trivial,
    fun v x t => w.natural v ((x,t),const j _) trivial,?_,?_⟩,
    fun x t => (val_eq v ((x,t),const j _) trivial).trans (congrArg p.app (e x))⟩
  · intro n x
    exact (val_eq m ((x,const 0 n),const j n) (.inl ⟨trivial,rfl⟩)).trans
      ((atLeft p s H x _).trans (congrArg (p.thenMap s).app (e x)))
  intro n x
  exact (val_eq m ((x,const 1 n),const j n) (.inr ⟨trivial,rfl⟩)).trans
    ((atRight p s H x _).trans (e x))

include r in
theorem carry_iff (k : KanFibration p) (h : Homotopic f g) :
    ContractibleAt p s f ↔ ContractibleAt p s g := by
  induction h with
  | step L =>
    let H : Map (slab K) X := ⟨fun x => L.run x.1 x.2,fun u x => L.natural u x.1 x.2⟩
    exact ⟨carry r k H 0 1 L.start L.finish,carry r k H 1 0 L.finish L.start⟩
  | symm _ e => exact e.symm
  | trans _ _ h t => exact h.trans t

include r in
theorem contracted (k : KanFibration p) (h : Homotopic (p.thenMap s) (identity X)) :
    ContractibleAt p s (identity X) :=
  (carry_iff r k h).mp
    ⟨⟨fun x _ => (p.thenMap s).app x,fun u x _ => (p.thenMap s).natural u x,
      fun x => congrArg s.app (r (p.app x)).symm,fun _ => rfl⟩,fun _ _ => rfl⟩

end KanFibration
end WeakUnits.Pasting
