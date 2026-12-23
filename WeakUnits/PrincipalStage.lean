module
public import WeakUnits.LocalRestrictions

@[expose] public section

/-! # The principal section is the initial presentation at a single attachment -/
namespace WeakUnits.Theta.Attachment
open Site Ordinary Bar
open Pasting (Simp Map Arrow PartialMap Sub KanObject KanFibration HEquiv TrivialFibration)
variable {C : Cat} {P : SetPre C} {B D : Part P} {T : Pre C}
  {x y z : C.Obj} {m n k : Nat} {K L : Simp} {U : Sub K} {W : Sub L}

/-- The only non-old sections of the principal representable have
    source equal to its own shape, with identity generating map. -/
def Atomic (B : Part P) (s : P.obj y) :=
  ∀ {x} (f : C.hom x y), ¬ B.has (P.res f s) → x = y ∧ HEq f (C.unit y)

theorem Atomic.single {s : P.obj y} (a : Atomic B s) : Single B s := by
  intro x f g h e
  exact eq_of_heq ((a f h).2.trans (a g (fun t => h ((congrArg B.has e).mpr t))).2.symm)

structure Stage (B : Part P) where
  globe : Fresh B
  atomic : Atomic B globe.label
  leg : ∀ i : Fresh (adjoin B globe.label), C.hom globe.src i.src
  value : ∀ i, P.res (leg i) i.label = globe.label
  unique : ∀ (i) (f : C.hom globe.src i.src), P.res f i.label = globe.label → f = leg i

namespace Stage
variable (S : Stage B)

abbrev domain := adjoin B S.globe.label
abbrev punctured := index S.domain

theorem old : Below B S.domain := includes _ _

theorem natural {a b : S.punctured.Obj} (f : S.punctured.Hom a b) :
    C.mul (S.leg a) f.val = S.leg b :=
  S.unique _ _ ((P.comp _ _ _).symm.trans
    ((congrArg (P.res (S.leg a)) f.property).trans (S.value a)))

variable (d : Problem B T U)

abbrev target := d.atSection S.globe.label
abbrev family := d.diagram S.domain

def based : Diagram.Base (S.family d) (S.target d) where
  proj i := d.along (S.leg i) (S.value i)
  fixed := by
    intro a b n f t
    apply Subtype.ext
    apply Map.ext
    intro m z
    exact (T.comp _ _ _).trans (congrArg (fun e => (T.act e).app (t.val.app z)) (S.natural f))

def cone : Map d.solutions (S.family d).limit where
  app t :=
    { val := fun p u => (d.localize p.first.label).app (d.solutions.act u t)
      natural := fun v p u => (d.localize_natural (p.front v).val (p.front v).property
        (d.solutions.act (v.comp u) t)).symm }
  natural _ _ := rfl

def compare : Map d.solutions (S.based d).limit.space where
  app t := ⟨(d.localize S.globe.label).app t,(S.cone d).app t,fun p u =>
    d.localize_natural (S.leg _) (S.value p.first) (d.solutions.act u t)⟩
  natural _ _ := rfl

end Stage

end WeakUnits.Theta.Attachment
