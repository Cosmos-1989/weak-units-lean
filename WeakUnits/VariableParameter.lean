module
public import WeakUnits.FixedMapFibration

@[expose] public section

/-! # Extension for a moving base with the prescribed subobject fixed -/
namespace WeakUnits.Pasting.Fillers
open Theta (times)
variable {X Y K L H : Simp} {U : Sub K} {W : Sub L} {m n k : Nat}
  {p : Map X Y} {l : PartialMap U X} {r : PartialMap (full K) Y}

namespace FixedMaps
variable {d : PartialMap U Y} (e : l.post p = d)

theorem varying (k : KanFibration p)
    (h : ∀ r : PartialMap (full K) Y, l.post p = r.restr (inc U) → Acyclic (space p l r))
    (a : PartialMap (wall W U) X) (b : PartialMap (full (times L K)) Y)
    (j : ∀ {n} (t : L.obj n) (s : K.obj n) u, a.val (t,s) (.inr u) = l.val s u)
    (v : a.post p = b.restr (inc _)) :
    ∃ q : PartialMap (full (times L K)) X, q.restr (inc _) = a ∧ q.post p = b := by
  let d := l.post p
  have hb {n} (t : L.obj n) (s : K.obj n) u : b.val (t,s) trivial = d.val s u :=
    (val_eq v (t,s) (.inr u)).symm.trans (congrArg p.app (j t s u))
  let α : PartialMap W (maps l) := curry a ⟨j,fun _ _ => rfl⟩
  let β : Map L (maps d) := extendMap b hb (fun _ => rfl)
  have e : l.post p = d := rfl
  have eq : α.post (push e) = β.partial.restr (inc W) := by
    apply PartialMap.ext
    intro n t g
    apply Subtype.ext
    apply Map.ext
    exact fun z => val_eq v (L.act z.2 t,z.1) (.inl (W.stable z.2 g))
  obtain ⟨m,u,r⟩ := trivial_push e k (fun s hs => h s hs.symm) (inc W) α β.partial eq
  refine ⟨uncurry m.global,?_,?_⟩
  · apply PartialMap.ext
    rintro n ⟨t,s⟩ (g|g)
    · exact (congrArg (fun z => evaluate z s) (val_eq u t g)).trans
        (curry_value a (p := terminate X) (r := (terminate K).partial) ⟨j,fun _ _ => rfl⟩ t g s)
    exact (((m.val t trivial).property s (Arrow.ident _)).1 g).trans (j t s g).symm
  apply PartialMap.ext
  rintro n ⟨t,s⟩ _
  exact (congrArg (fun z => evaluate z s) (val_eq r t trivial)).trans
    (b.val_eq _ _ (congrArg (fun x => (x,s)) (L.ident t)))

end FixedMaps
end WeakUnits.Pasting.Fillers
