module
public import WeakUnits.IndexedMapping

@[expose] public section

/-! # Relative natural extensions from the fixed arrowwise solution spaces -/
namespace WeakUnits.Theta.Indexed
open Site Ordinary Bar
open Pasting (Map Simp Arrow PartialMap Sub KanFibration TrivialFibration KanObject HEquiv)
variable {J : Category.{0,0}} {C : Cat} {a b c : J.Obj} {x y z : C.Obj} {m n k : Nat}

variable {L M N : Source J C} {T R S : Target J C} {K : Simp} {U V : Sub K}

open Pasting.Fillers
variable (i : SourceMap L M) (top : PartialMap U (maps M T))
    (base : PartialMap (Pasting.full K) (maps L T))


def Arrowwise : Prop :=
  ∀ {a b} (j : J.Hom a b), Acyclic (Pasting.Fillers.space (along (i.val b) (T.obj a))
    (top.post (cross M T j)) (base.post (cross L T j)))

theorem extend_split (h : T.Splitting) (g : Arrowwise i top base) :
    Extensible (project i T) top base := by
  intro H W t e
  let d := Family.unpack t
  let q := Family.unpack (large H base)
  let u : Pasting.Below (wall W U) (Pasting.full _) := inc (wall W U)
  have w : d.pre i = q.sub u :=
    congrArg Family.unpack (show t.post (project i T) = (large H base).restr u from
      PartialMap.ext e.2)
  have k : Local i u d q := by
    intro a b j n
    have fixed : Fixed (along (i.val b) (T.obj a)) (top.post (cross M T j))
        (base.post (cross L T j)) (t.post (cross M T j)) :=
      ⟨fun x y m => congrArg (cross M T j).app (e.1 x y m),
        fun z k => congrArg (cross L T j).app (e.2 z k)⟩
    exact extend_frame (extensible (g j)) fixed n
  obtain ⟨v,f,l⟩ := lift_split i u d q h w k
  exact ⟨v.pack,congrArg Family.pack f,fun z => Pasting.val_eq
    (congrArg Family.pack l) z trivial⟩

theorem extend (h : Injective T) (g : Arrowwise i top base) :
    Extensible (project i T) top base := by
  exact extend_split i top base (Classical.choice (Target.splits h)) g

/-- The statement includes the empty parameter boundary, hence a vertex,
and gives extension of every parameter family relative to any subobject. -/
theorem natural_split (h : T.Splitting) (e : top.post (project i T) = base.restr (inc U))
    (g : Arrowwise i top base) :
    Acyclic (Pasting.Fillers.space (project i T) top base) :=
  acyclic e (extend_split i top base h g)

theorem natural (h : Injective T) (e : top.post (project i T) = base.restr (inc U))
    (g : Arrowwise i top base) :
    Acyclic (Pasting.Fillers.space (project i T) top base) :=
  acyclic e (extend i top base h g)

end WeakUnits.Theta.Indexed
