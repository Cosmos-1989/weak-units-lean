module
public import WeakUnits.LiftEvaluation

@[expose] public section

/-! # Relative extension on function complexes along a monic weak equivalence -/
namespace WeakUnits.Theta.Bisimplex
open Site Pasting
noncomputable section
namespace Total
variable {a b c k l m n : Nat} {X Y Z : Pre delta} {A B E K L S : Simp}

open Functions

variable {i : Map A B} {p : Map E S} {U V : Pasting.Sub K}

theorem corner_lift (m : ∀ n, Function.Injective (@i.app n)) (v : VerticalTest i)
    (h : KanFibration p) (j : Below U V)
    (a : PartialMap U (functions B E)) (b : PartialMap V (functions A E))
    (c : PartialMap V (functions B S))
    (l : a.post (pre i E) = b.restr j)
    (r : a.post (post B p) = c.restr j) (d : b.post (post A p) = c.post (pre i S)) :
    ∃ g : PartialMap V (functions B E), g.restr j = a ∧
      g.post (pre i E) = b ∧ g.post (post B p) = c := by
  have e : Boxes.Pair i j.embed (decode b) (decode a) := fun x y =>
    congrArg (fun q => Map.app (decode q) (x,y)) l.symm
  let s := Boxes.glue m j.one e
  let t : Below (Boxes.union i.range j.embed.range) (Pasting.full _) := fun _ _ => trivial
  have sq : s.map.post p = (decode c).partial.restr t := by
    apply PartialMap.ext
    rintro n ⟨x,y⟩ (⟨w,hx⟩|⟨w,hy⟩)
    · change i.app w = x at hx
      subst x
      exact (congrArg p.app (s.west w y)).trans (congrArg (fun q => Map.app (decode q) (w,y)) d)
    change j.embed.app w = y at hy
    subst y
    exact (congrArg p.app (s.south x w)).trans (congrArg (fun q => Map.app (decode q) (x,w)) r)
  obtain ⟨f,u,w⟩ := h t (Boxes.total (Boxes.left v _)) _ _ sq
  let g := f.global
  refine ⟨encode g,inject (Map.ext fun x => ?_),inject (Map.ext fun x => ?_),
    inject (Map.ext fun x => ?_)⟩
  · exact (congrArg (fun q => Map.app q (x.1,j.embed.app x.2)) (decode_encode g)).trans
      ((val_eq u _ (.inr ⟨x.2,rfl⟩)).trans (s.south x.1 x.2))
  · exact (congrArg (fun q => Map.app q (i.app x.1,x.2)) (decode_encode g)).trans
      ((val_eq u _ (.inl ⟨x.1,rfl⟩)).trans (s.west x.1 x.2))
  exact (congrArg (fun q => p.app (Map.app q x)) (decode_encode g)).trans (val_eq w x trivial)

end Total
end
end WeakUnits.Theta.Bisimplex
