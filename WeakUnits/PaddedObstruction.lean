module
public import WeakUnits.LoopObstruction
public import WeakUnits.CutMaps

@[expose] public section

/-! # Pullback of a simplicial obstruction along the projected padding map -/
namespace WeakUnits.CutMaps
open Ordinary Bar
variable {I J : Thin} {B W : Type}

def Thin.category (I : Thin) : Category.{0,0} where
  Obj := I.Obj
  Hom x y := PLift (I.le x y)
  one _ := ⟨I.refl _⟩
  mul f g := ⟨I.trans f.down g.down⟩
  left _ := rfl
  right _ := rfl
  assoc _ _ _ := rfl

def Map.functor (f : Map I J) : Fun I.category J.category :=
  ⟨f.app,fun u => ⟨f.mono u.down⟩,fun _ => rfl,fun _ _ => rfl⟩

def change {f g : Map I J} (p : Below f g) : Change f.functor g.functor :=
  ⟨fun x => ⟨p x⟩,fun _ => rfl⟩

theorem order_path {f g : Map I J} (p : Zigzag f g) :
    Pasting.Homotopic (induced f.functor) (induced g.functor) := by
  induction p with
  | up a => exact .step (change a).path
  | reverse _ h => exact h.symm
  | join _ _ h k => exact h.trans k

variable (F : Padding.Frame B W)

abbrev oldFlags := (flags (source F)).category
abbrev newFlags := (flags (target F)).category
abbrev padFlags : Fun (oldFlags F) (newFlags F) := (onFlags (midpoint F)).functor

theorem pad_null :
    Pasting.Homotopic (induced (padFlags F))
      (induced (fix (oldFlags F) (K := newFlags F) (vertex (tip F)))) :=
  order_path (null_flag_map F)

open Pasting (Simp KanFibration KanObject)
open Pasting.Fillers (Acyclic)
open Diagram.Base (OneType)

theorem padded {J : Category.{0,0}} {Z : Simp} {P : Diagram J}
    (A : Diagram.Base P Z) (d : ∀ i, Acyclic (P.obj i)) (k : KanObject Z)
    (l : ∀ i, KanFibration (A.proj i)) (g : Fun (newFlags F) J)
    {b : (oldFlags F).Obj} (h : Obstruction.Connected (oldFlags F).Hom b)
    (z : OneType Z) :
    Acyclic (A.reindex (seq (padFlags F) g)).limit.space := by
  let c : (newFlags F).Obj := vertex (tip F)
  have e : (induced (fix (oldFlags F) c)).thenMap (induced g) =
      induced (fix (oldFlags F) (g.obj c)) :=
    Pasting.Map.ext fun p => Bar.String.ext (fun _ _ => rfl)
      (fun _ _ _ _ => heq_of_eq (g.one c))
  have w : Pasting.Homotopic (induced (seq (padFlags F) g))
      (induced (fix (oldFlags F) (g.obj c))) :=
    ((pad_null F).post (induced g)).trans (.of_eq e)
  intro L U
  exact A.substitution d k l _ w h z U

end WeakUnits.CutMaps
