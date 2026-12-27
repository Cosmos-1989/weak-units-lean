module
public import WeakUnits.JoinTransfer
public import WeakUnits.ThinIso
public import WeakUnits.SmallKanReplacement
public import WeakUnits.PathObjectKan

@[expose] public section

/-! # Preorder nerves and the vertical mapping test -/
namespace WeakUnits.Join.Nerves
open CutMaps CutMaps.Nerve Relative.Terminal
open Pasting (Simp HEquiv KanTest)
open Theta.Descent (ordinalOp Acyclic)
variable {I J L : Thin} {P : I.Obj → Prop}

def simp (I : Thin) : Simp where
  obj := Simplex I
  act u s := thenMap (ordinalOp u) s
  ident _ := rfl
  comp _ _ _ := rfl

def map (f : Map I J) : Pasting.Map (simp I) (simp J) :=
  ⟨fun s => thenMap s f,fun _ _ => rfl⟩

theorem zig {f g : Map I J} (h : Zigzag f g) : Pasting.Homotopic (map f) (map g) := by
  induction h with
  | up e =>
    exact .step ⟨fun s t => interpolate e s (Pasting.PathObject.boolean t),
      fun _ _ _ => rfl,fun _ => map_eq fun _ => rfl,fun _ => map_eq fun _ => rfl⟩
  | reverse _ w => exact w.symm
  | join _ _ w u => exact w.trans u

noncomputable def iso (e : OrderIso I J) : Pasting.SimpIso (simp I) (simp J) where
  to := map e.forward
  inv := map e.backward
  left _ := map_eq fun _ => e.left _
  right _ := map_eq fun _ => e.right _

theorem iso_equiv (e : OrderIso I J) : HEquiv (map e.forward) := HEquiv.of_iso (iso e)

def part (I : Thin) (P : I.Obj → Prop) : Relative.Terminal.Part (simp I).asSpace where
  holds s := All P s
  stable u _ h := h.pre u

theorem anodyne (h : Acyclic I P) : Vertical.Anodyne (part I P) := by
  intro K Z W k a
  obtain ⟨b,e⟩ := h (W := W) k ⟨fun s t p => a.val (s,t) p,fun u s t p => a.nat u (s,t) p⟩
  exact ⟨fun q => b.val q.1 q.2 (.inl fun _ => trivial),fun u q => b.nat u _ _ _,
    fun q p => (e q.1 q.2 p _).symm⟩

theorem inclusion (h : Acyclic I P) : KanTest (map (incl I P)) := by
  apply KanTest.of_extension
  · intro n s t e
    exact map_eq fun i => Subtype.ext (congrArg (fun r : Simplex I n => r.app i) e)
  apply Vertical.Anodyne.change (anodyne h)
  intro n s
  constructor
  · exact fun p => ⟨factor s p,rfl⟩
  rintro ⟨t,rfl⟩
  exact fun i => (t.app i).property

end WeakUnits.Join.Nerves
