module
public import WeakUnits.BandWords

@[expose] public section

variable {width : Nat}

/-! # A strict two-directional layer over the free words -/
namespace WeakUnits.Cells.Native.Labels.Arrays.PointModel
open WeakUnits.Tiles
open WeakUnits.Theta WeakUnits.Theta.Site WeakUnits.Theta.Positive
noncomputable section

namespace Model
variable {d : Nat} {i j : Fin width} {G : Grid} {D : Domain G}
    (E : Free D) {b c f : (vertex d width).Ends} {r s t : (Words d width).Ends}


theorem directions (p : (Words d width).next.P i r s t) : i.val = d ∨ i.val = d+1 := by
  cases p with
  | low p => exact Or.inl (direction p)
  | top h => exact Or.inr h

theorem aligned (p : (Words d width).next.P i r s t) (P : Wall E r) (Q : Wall E s)
    (h : i.val ≠ d) : P.val.tgt = Q.val.src := by
  cases p with
  | top _ => exact nextTo E P Q
  | low p => exact False.elim (h (direction p))

def layer (E : Free D) (d : Nat) : Layer (Words d width).next where
  X := Wall E
  op := glue E
  laws := by
    constructor
    · intro i a b c l m n p _ q _ x y z
      apply Subtype.ext
      change mix E d i (mix E d i x.val y.val) z.val = mix E d i x.val (mix E d i y.val z.val)
      by_cases k : i.val = d
      · simp only [mix,ite_eq_left k]
        exact Band.tensor_assoc
      simp only [mix,ite_eq_right k]
      exact Band.seq_assoc (aligned E p x y k) (aligned E q y z k)
    intro i j a b c d' l m n r s h p q _ k _ _ x y z w
    have ij : i.val < j.val := h
    have i₁ := directions p
    have i₂ := directions k
    have t : i.val = d := by omega
    have u : j.val ≠ d := by omega
    apply Subtype.ext
    change mix E d i (mix E d j x.val y.val) (mix E d j z.val w.val) =
      mix E d j (mix E d i x.val z.val) (mix E d i y.val w.val)
    simp only [mix,ite_eq_left t,ite_eq_right u]
    exact (Band.exchange (aligned E p x y u) (aligned E q z w u)).symm

def read (r : (Words d width).Ends) (x : (Faces d width).X r) : Band D (G.src E.p) :=
  (extension (layer E d) (G := fun _ => Unit) (fun r _ => generate E r) r x).val

theorem read_src (x : (Faces d width).X r) : (read E r x).src = word E r.src :=
  (extension (layer E d) (G := fun _ => Unit) (fun r _ => generate E r) r x).property.1

theorem read_tgt (x : (Faces d width).X r) : (read E r x).tgt = word E r.tgt :=
  (extension (layer E d) (G := fun _ => Unit) (fun r _ => generate E r) r x).property.2

theorem read_mul (p : (Words d width).next.P i r s t) (x : (Faces d width).X r) (y : (Faces d width).X s) :
    read E t ((Faces d width).op p x y) = mix E d i (read E r x) (read E s y) :=
  congrArg Subtype.val ((free_extension (layer E d) (G := fun _ => Unit)
    (fun r _ => generate E r)).1 p x y)

end Model
end
end WeakUnits.Cells.Native.Labels.Arrays.PointModel
