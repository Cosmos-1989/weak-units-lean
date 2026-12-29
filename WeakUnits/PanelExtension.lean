module
public import WeakUnits.AdjustOverDiscreteBase
public import WeakUnits.HornDeformation

@[expose] public section

/-! # Extension into the cofree panel over a prescribed simplex -/
namespace WeakUnits.Theta.Bisimplex
open Site Pasting
noncomputable section
namespace Total
variable {a b c k l m n : Nat} {X Y Z : Pre delta} {A B E K L S : Simp}

open Functions
variable {U V : Pasting.Sub A}

def enter (i : Below U V) (L : Simp) :=
  (baseMap i.embed).tensor L

theorem enter_mono (i : Below U V) (L : Simp) : SmallObject.Mono (enter i L) :=
  by
    intro n m a b e
    have d := congrArg Prod.snd e
    exact Prod.ext (i.one n (congrArg Prod.fst e)) d

def flip (B L : Simp) : Map (times L B) (diag (panel B L)) :=
  ⟨fun t => (t.2,t.1),fun _ _ => rfl⟩

theorem extend_box (h : KanObject K) (i : Below U V) (w : Vertical.Anodyne (inside U V))
    (a : Transform (panel U.toSimp L) (box K)) :
    ∃ b : Transform (panel V.toSimp L) (box K), (enter i L).thenMap b = a := by
  let f := (flip U.toSimp L).thenMap (take a)
  obtain ⟨g,e⟩ := Functions.object (X := L) h i w (encode f)
  let r : Map (diag (panel V.toSimp L)) K :=
    ⟨fun t => (decode g).app (t.2,t.1),fun u t => (decode g).natural u (t.2,t.1)⟩
  refine ⟨give r,take_injective ?_⟩
  rw [take_pre,take_give]
  apply Map.ext
  intro m t
  exact congrArg (fun b => Map.app b (m := m) (t.2,t.1))
    ((congrArg decode e).trans (decode_encode f))

def label (u : Map A S) (L : Simp) : Transform (panel A L) (base S) :=
  ⟨fun _ => ⟨fun t => u.app t.1,fun _ _ => rfl⟩,fun f t => u.natural f t.1⟩

theorem extend_panel (h : KanObject K) (i : Below U V) (w : Vertical.Anodyne (inside U V))
    (a : Transform (panel U.toSimp L) (cofree S K))
    (b : Transform (panel V.toSimp L) (base S))
    (e : a.thenMap (Pre.fst _ _) = (enter i L).thenMap b) :
    ∃ t : Transform (panel V.toSimp L) (cofree S K), (enter i L).thenMap t = a ∧
      t.thenMap (Pre.fst _ _) = b := by
  obtain ⟨c,d⟩ := extend_box h i w (a.thenMap (Pre.snd _ _))
  exact ⟨b.pair c,Transform.ext fun _ _ x =>
    Prod.ext (SmallObject.apply_eq e.symm x) (SmallObject.apply_eq d x),rfl⟩

end Total
end
end WeakUnits.Theta.Bisimplex
