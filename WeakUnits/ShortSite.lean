module
public import WeakUnits.LowerEmbedding

@[expose] public section

/-! # The positive pure site of height at most n is the lower full sieve in height n+1 -/
namespace WeakUnits.Theta.Positive.PureSite
open Site Strings Collapse Rect
open Pasting (Arrow Simp Map TrivialFibration KanObject HEquiv)
noncomputable section
variable {n : Nat} {x y z : (theta n).Obj}


namespace Lower

def included (n : Nat) : Index (arrows n) (arrows (n+1)) where
  obj x := ⟨_,(pure_iff _ _).mpr x.property⟩
  map f := (Reduction.top n).i.map f
  ident _ := (Reduction.top n).i.ident _
  comp f g := (Reduction.top n).i.comp f g
  keep h := (positive n _).mpr h

def short (n : Nat) : Subsite (arrows (n+1)) where
  mem x := (height (n+1)).low x.val
  pt := fun i => Fin.elim0 i

theorem stable (n) : Augmented.Crible (short n) :=
  fun f h => reflects_height (n+1) f h

def lift (n) : Index (arrows n) (short n).arrows :=
  (short n).narrow (included n) (fun _ => Reduction.low_obj n _)

theorem same (n) : Index.Bijective (lift n) where
  injective := fun _ _ e => Subtype.ext ((embedding n).injective
    (congrArg (fun a : (short n).cat.Obj => a.val.val) e))
  onto := by
    intro t
    obtain ⟨x,h⟩ := (Reduction.low_iff n t.val.val).mp t.property
    have z : Rect.Pure (n+1) ((Reduction.top n).i.obj x) :=
      (congrArg (Rect.Pure _) h).mpr t.val.property
    exact ⟨⟨x,(pure_iff _ _).mp z⟩,Subtype.ext (Subtype.ext h)⟩
  faithful := by
    intro x y a b e
    exact (embedding n).faithful (x := x.val) (y := y.val) e
  full := fun f => (embedding n).full f
  reflect f := (positive n f).mp

theorem fibrant {P : Space (arrows (n+1))} (k : Fibrant P) :
    Fibrant (P.pull (included n)) :=
  (same n).fibrant (Augmented.Crible.fibrant (stable n) k)

def restrict (T : Pre (siteCat (n+1))) : Pre (siteCat n) :=
  Augmented.presheaf ((Augmented.forget T).pull (included n))

theorem injective {T : Pre (siteCat (n+1))} (k : InjectiveFibrant T) :
    InjectiveFibrant (restrict T) :=
  Augmented.extend_fibrant (fibrant (Augmented.forget_fibrant k))

end Lower

end
end WeakUnits.Theta.Positive.PureSite
