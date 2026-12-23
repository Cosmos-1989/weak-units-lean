module
public import WeakUnits.MovingPathSpace
public import WeakUnits.SaturatedSquare
public import WeakUnits.ClosedComponents

@[expose] public section

/-! # Truncation on a union of connected components -/
namespace WeakUnits.Pasting.Fillers
open Theta (times)
variable {X Y K L H : Simp} {U : Sub K} {W : Sub L} {m n k : Nat}
  {p : Map X Y} {l : PartialMap U X} {r : PartialMap (full K) Y}

open ComponentsOf
variable {S : Sub X}

theorem sub_fibration (h : Closed S) : KanFibration S.incl := by
  intro K U V i w a b e
  have ok := @detect _ _ (Boxes.within U V) w _ h b.asMap (by
    intro n t l
    exact (congrArg S.has (val_eq e t.val l)).mp (a.val t.val l).property)
  exact ⟨⟨fun t g => ⟨b.val t g,ok ⟨t,g⟩⟩,fun u t g => Subtype.ext (b.natural u t g)⟩,
    PartialMap.ext fun t g => Subtype.ext (val_eq e t g).symm,rfl⟩

theorem union_zero (h : Closed S) (v : Truncated X) : Truncated S.toSimp := by
  intro K U V i a b e
  let f : Map (discrete S.toSimp.components) (discrete X.components) :=
    ⟨S.incl.components,fun _ _ => rfl⟩
  have u : (a.post S.incl).post X.quotient = (b.post f).restr i :=
    PartialMap.ext fun t g => (S.incl.quotient_natural _).trans
      (congrArg S.incl.components (val_eq e t g))
  obtain ⟨z,d,w⟩ := v i (a.post S.incl) (b.post f) u
  have inside {m} (t : K.obj m) (g : V.has t) : S.has (z.val t g) := by
    obtain ⟨q,r⟩ := S.toSimp.quotient_onto 0 (b.val t g)
    exact h ((S.incl.quotient_natural q).trans
      ((congrArg S.incl.components r).trans (val_eq w t g).symm)) q.property
  refine ⟨⟨fun t g => ⟨_,inside t g⟩,fun u t g => Subtype.ext (z.natural u t g)⟩,
    PartialMap.ext fun t g => Subtype.ext (val_eq d t g),?_⟩
  apply PartialMap.ext
  intro m t g
  let y : S.toSimp.obj m := ⟨_,inside t g⟩
  have j : Function.Injective S.incl.components := by
    intro c d
    obtain ⟨a,rfl⟩ := S.toSimp.quotient_onto 0 c
    obtain ⟨b,rfl⟩ := S.toSimp.quotient_onto 0 d
    rw [S.toSimp.quotient_zero,S.toSimp.quotient_zero]
    exact h.one
  exact j ((S.incl.quotient_natural y).symm.trans (val_eq w t g))

theorem mono_between (t : KanFibration p) (u : ∀ m, Function.Injective (p.app (m := m)))
    (x y : X.obj 0) : TrivialFibration (betweenMap p x y) := by
  intro K U V i a b e
  obtain ⟨q,d,w⟩ := transport_lifts x p t i (a.post (Arc.fibre (finish x) y).incl)
    (b.post (Arc.fibre (finish (p.app x)) (p.app y)).incl)
    (PartialMap.ext fun r g => congrArg Subtype.val (val_eq e r g))
  have r {m} (s : K.obj m) (g : V.has s) :
      (finish x).app (q.val s g) = X.constant y _ :=
    u m ((congrArg (finish (p.app x)).app (val_eq w s g)).trans
      ((b.val s g).property.trans (p.natural (Arrow.drop m) y).symm))
  exact ⟨⟨fun s g => ⟨_,r s g⟩,fun v s g => Subtype.ext (q.natural v s g)⟩,
    PartialMap.ext fun s g => Subtype.ext (val_eq d s g),
    PartialMap.ext fun s g => Subtype.ext (val_eq w s g)⟩

theorem Level.union (h : Closed S) (t : KanObject X) (v : Level n X) :
    Level n S.toSimp := by
  cases n with
  | zero => exact union_zero h v
  | succ n =>
    intro x y
    exact Level.of_trivial (mono_between (sub_fibration h) (fun _ _ _ e => Subtype.ext e) x y)
      (between_kan t _ _) (v _ _)

end WeakUnits.Pasting.Fillers
