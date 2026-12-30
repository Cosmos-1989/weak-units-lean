module
public import WeakUnits.DisjointBoundaries
public import WeakUnits.FiniteTowerMaps

@[expose] public section

/-! # Strict towers obtained by adjoining disjoint families of globular cells -/
namespace WeakUnits.Cells.Native.Union
open Tower (Strict)
noncomputable section
variable {I B : Type} {d w n : Nat} {C : I → Type}
    {S : ∀ i, Signature (C i) d w} {T : Signature B d w}
    {f : ∀ i, FaceMap (S i) T} {A : ∀ i, Layer (S i)}

inductive Forms {I : Type} {w : Nat} :
    ∀ {d n : Nat} {C : I → Type} {B : Type} {S : ∀ i, Signature (C i) d w}
      {T : Signature B d w} {f : ∀ i, FaceMap (S i) T} (_s : Separated f)
      (U : ∀ i, Tower w (S i) n) (V : Tower w T n), (∀ i, Strict (f i) (U i) V) → Prop
  | last {d : Nat} {C : I → Type} {B : Type} {S : ∀ i, Signature (C i) d w}
      {T : Signature B d w} {f : ∀ i, FaceMap (S i) T} (s : Separated f)
      (A : ∀ i, Layer (S i)) :
    Forms s (fun i => .last (A i)) (.last (layer s A)) (fun i => .last (put s A i))
  | step {d n : Nat} {C : I → Type} {B : Type} {S : ∀ i, Signature (C i) d w}
      {T : Signature B d w} {f : ∀ i, FaceMap (S i) T} {s : Separated f}
      {A : ∀ i, Layer (S i)} {U : ∀ i, Tower w (A i).next n}
      {V : Tower w (layer s A).next n} {j : ∀ i, Strict (node s A i) (U i) V}
      (h : d < w) (e : Forms (nodes s A) U V j) :
    Forms s (fun i => .step h (A i) (U i)) (.step h (layer s A) V)
      (fun i => .step (put s A i) (j i))

structure Fan (s : Separated f) (U : ∀ i, Tower w (S i) n) where
  obj : Tower w T n
  inc : ∀ i, Strict (f i) (U i) obj
  forms : Forms s U obj inc

theorem exists_fan (s : Separated f) (U : ∀ i, Tower w (S i) n) (b : d + n ≤ w) :
    Nonempty (Fan s U) := by
  induction n generalizing d C B with
  | zero =>
    have e : (fun i => Tower.last (U i).layer) = U := funext fun i => (U i).at_zero
    rw [← e]
    exact ⟨⟨_,_,Forms.last s (fun i => (U i).layer)⟩⟩
  | succ n ih =>
    have h : d < w := by omega
    let L := fun i => (U i).layer
    obtain ⟨F⟩ := ih (nodes s L) (fun i => (U i).tail) (by omega)
    have e : (fun i => Tower.step h (L i) (U i).tail) = U :=
      funext fun i => (U i).rebuild
    rw [← e]
    exact ⟨⟨_,_,Forms.step h F.forms⟩⟩

end
end WeakUnits.Cells.Native.Union
