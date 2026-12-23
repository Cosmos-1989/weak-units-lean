module
public import WeakUnits.TileFrameGrid

@[expose] public section

/-! # Full faithfulness on the groupoid including unmatched symbols -/
namespace WeakUnits.Tiles
open Ordinary
noncomputable section

namespace Frame

variable {T : Frame} {p q r s t u v w : T.Obj}
  {a b c : (T.hom p q).Obj} {l m n : (T.hom r s).Obj}


variable (L : Laws T) (g : T.Box → T.Box)

theorem face_cases {x : T.Box} (z : Face (G := grid L) x) (i : x.src = p) (j : x.tgt = q) :
    x = .blank p q ∨ ∃ t : (T.hom p q).Obj, x = point t := by
  obtain ⟨a,b,rfl⟩ | ⟨a,b,c,rfl⟩ := root L x z
  · exact .inl (by cases i; cases j; rfl)
  cases i
  cases j
  exact .inr ⟨c,rfl⟩

theorem blank_left {x : T.Box} (h : Link (G := grid L) x (.blank p q) (point a)) : False := by
  obtain ⟨h,k⟩ := h
  cases x <;> cases h <;> cases k

theorem blank_right {x : T.Box} (h : Link (G := grid L) x (point a) (.blank p q)) : False := by
  obtain ⟨h,k⟩ := h
  cases x <;> cases k <;> cases h

theorem node_inj {x y : Iso (T.hom p q) a b} (k : Box.node x = Box.node y) : x = y := by
  cases k
  rfl

theorem fully_actual (a b : (T.hom p q).Obj)
    (F : (T.hom p q).Obj → (T.hom r s).Obj)
    (f : Iso (T.hom p q) a b → Iso (T.hom r s) (F a) (F b))
    (img : ∀ a, g (point a) = point (F a)) (map : ∀ x, g (.node x) = .node (f x))
    (inj : Function.Injective f) (onto : Function.Surjective f) :
    Fully (G := grid L) g (point a) (point b) := by
  constructor
  · intro t z
    rw [img,img] at z
    obtain ⟨v,rfl⟩ := actual L z
    obtain ⟨w,rfl⟩ := onto v
    exact ⟨.node w,⟨rfl,rfl⟩,map w⟩
  intro x y i j k
  obtain ⟨u,rfl⟩ := actual L i
  obtain ⟨v,rfl⟩ := actual L j
  rw [map,map] at k
  have q : f u = f v := node_inj k
  rw [inj q]

theorem fully {x y : T.Box}
    (F : (T.hom p q).Obj → (T.hom r s).Obj)
    (f : ∀ {a b}, Iso (T.hom p q) a b → Iso (T.hom r s) (F a) (F b))
    (zero : g (.blank p q) = .blank r s)
    (img : ∀ a, g (point a) = point (F a))
    (map : ∀ {a b} (u : Iso (T.hom p q) a b), g (.node u) = .node (f u))
    (full : ∀ a b, Function.Injective (f (a := a) (b := b)) ∧ Function.Surjective (f (a := a) (b := b)))
    (l : Face (G := grid L) x) (k : Face (G := grid L) y)
    (a : x.src = p) (b : x.tgt = q) (c : y.src = p) (d : y.tgt = q) :
    Fully (G := grid L) g x y := by
  obtain rfl | ⟨u,rfl⟩ := face_cases L l a b
  · obtain rfl | ⟨v,rfl⟩ := face_cases L k c d
    · constructor
      · intro w h
        rw [zero] at h
        exact ⟨.blank p q,⟨rfl,rfl⟩,zero.trans (at_blank L h).symm⟩
      exact fun h i _ => (at_blank L h).trans (at_blank L i).symm
    constructor
    · intro w h
      rw [zero,img] at h
      exact False.elim (blank_left L h)
    exact fun h => False.elim (blank_left L h)
  obtain rfl | ⟨v,rfl⟩ := face_cases L k c d
  · constructor
    · intro w h
      rw [zero,img] at h
      exact False.elim (blank_right L h)
    exact fun h => False.elim (blank_right L h)
  exact fully_actual L g u v F f img map (full u v).1 (full u v).2

end Frame

end
end WeakUnits.Tiles
