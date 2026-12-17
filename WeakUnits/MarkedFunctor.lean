module
public import WeakUnits.MarkedAdjunction
public import WeakUnits.MarkingFunctor

@[expose] public section

/-! # Strict functoriality of the marked extension and naturality of the labelling -/
namespace WeakUnits.Theta
open Site

open Pasting (Arrow Simp Map simplex)
variable {C : Cat} {X Y Z T : Pre C} {K L M : Simp} {x y : C.Obj} {n m k : Nat}

namespace Positive
variable {W : Wide C} {P Q R : Space W} {B : Collapses C}

namespace Marking
variable (A : Marking B P) (F : Forms W)

structure Hom (A : Marking B P) (D : Marking B Q) where
  map : Mor P Q
  keep : ∀ i (v : (P.obj (B.upper i)).obj 0), A.has i v → D.has i ((map.val _).app v)

variable {A} {D : Marking B Q} {E : Marking B R}
namespace Hom
variable (h : Hom A D)

def unit (A : Marking B P) : Hom A A :=
  ⟨⟨fun _ => Pasting.identity _,fun _ _ _ => rfl⟩,fun _ _ t => t⟩

def seq (g : Hom D E) : Hom A E :=
  ⟨h.map.seq g.map,fun i v t => g.keep i _ (h.keep i v t)⟩

noncomputable def send : Marks.Hom (A.image F) (D.image F) where
  map := F.map h.map
  keep := by
    rintro i _ ⟨s,t,rfl⟩
    exact ⟨_,h.keep _ _ t,(F.map_place h.map (C.unit _) s).symm⟩

noncomputable def push : Transform (A.realization F) (D.realization F) := (h.send F).push

theorem natural : (A.label F).seq (arrow W (h.push F)) = h.map.seq (D.label F) :=
  Mor.ext fun x _ t => congrArg (D.image F).base (F.map_place h.map (C.unit x) t)

theorem ext {h k : Hom A D} (e : h.map = k.map) : h = k := by
  cases h
  cases k
  cases e
  rfl

theorem image_ext {X Y : Pre C} {a : Marks B X} {b : Marks B Y}
    {h k : Marks.Hom a b} (e : h.map = k.map) : h = k := by
  cases h
  cases k
  cases e
  rfl

theorem push_unit (A : Marking B P) : (unit A).push F = Transform.id _ := by
  have e : (unit A).send F = Marks.Hom.identity _ := by
    apply image_ext
    apply Transform.ext
    rintro x n ⟨y,f,t,s⟩
    exact F.on_sum (unit A).map t s
  exact (congrArg Marks.Hom.push e).trans (Marks.Hom.unit _)

theorem push_comp (g : Hom D E) : (h.seq g).push F = (h.push F).thenMap (g.push F) := by
  have e : (h.seq g).send F = (h.send F).seq (g.send F) :=
    image_ext (F.map_comp h.map g.map)
  exact (congrArg Marks.Hom.push e).trans (Marks.Hom.comp _ _)

def pre (T : Pre C) : Map (D.valid T).toSimp (A.valid T).toSimp where
  app p := ⟨(h.map.into _).app p.val,by
    intro i v k
    have e := p.property i _ (h.keep i v k)
    exact (congrArg (fun z => (p.val.val (B.upper i)).app (z,Arrow.ident _))
      ((h.map.val (B.upper i)).natural (Arrow.drop _) v).symm) ▸ e⟩
  natural _ _ := rfl

theorem natural_source (T : Pre C) :
    ((h.push F).into T).thenMap (A.select F T) = (D.select F T).thenMap (h.pre T) := by
  apply Pasting.Map.ext
  intro n p
  apply Subtype.ext
  apply Mor.ext
  intro x m t
  exact congrArg (fun z => (p.val x).app (m := m) (z,t.2))
    (congrArg (fun a => (Mor.val a x).app t.1) (h.natural F))

end Hom
end Marking
end Positive
end WeakUnits.Theta
