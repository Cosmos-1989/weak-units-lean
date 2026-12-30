module
public import WeakUnits.StrictNonunitalSums

@[expose] public section

/-! # Recovering the summand from the boundary of an arbitrary diagram -/
namespace WeakUnits.Cells.Native.Union
open Tower (Strict)
noncomputable section
variable {I B : Type} {d w n : Nat} {C : I → Type}
    {S : ∀ i, Signature (C i) d w} {T : Signature B d w}
    {f : ∀ i, FaceMap (S i) T} {A : ∀ i, Layer (S i)}
open Theta Theta.Site Theta.Strings Theta.Collapse.Wreath Theta.Positive
variable {s : Separated f}
variable {U : ∀ i, Tower w (S i) n} {V : Tower w T n} {j : ∀ i, Strict (f i) (U i) V}
open Tower.Coord (head)

def origin (s : Separated f) (A : ∀ i, Layer (S i)) :
    (Σ i, (A i).Ends) → (layer s A).Ends := fun x => (node s A x.1).map x.2

theorem origin_injective (s : Separated f) (A : ∀ i, Layer (S i)) :
    Function.Injective (origin s A) := by
  rintro ⟨i,⟨a,x,y⟩⟩ ⟨j,⟨b,z,v⟩⟩ e
  have r : (⟨i,a,x⟩ : Σ i, Σ a, (A i).X a) = ⟨j,b,z⟩ :=
    congrArg (fun c : (layer s A).Ends => unpack (f := f) (A := A) ⟨c.wall,c.src⟩) e
  have t : (⟨i,a,y⟩ : Σ i, Σ a, (A i).X a) = ⟨j,b,v⟩ :=
    congrArg (fun c : (layer s A).Ends => unpack (f := f) (A := A) ⟨c.wall,c.tgt⟩) e
  cases r
  cases t
  rfl

def Total (j : ∀ i, Strict (f i) (U i) V) : Prop :=
  ∀ (t : (theta n).Obj) (b : B) (x : (V.system.atShape t).X b),
    ∃ i a, ∃ y : ((U i).system.atShape t).X a, (f i).map a = b ∧
      HEq (((j i).onNerve.atShape t).val a y) x

theorem Total.onto (h : Total j)
    (e : Function.Injective (fun u : Σ i, C i => (f u.1).map u.2))
    (t : (theta n).Obj) (i : I) (a : C i) :
    Function.Surjective (((j i).onNerve.atShape t).val a) := by
  intro x
  obtain ⟨l,b,y,p,q⟩ := h t _ x
  have d : (⟨l,b⟩ : Σ i, C i) = ⟨i,a⟩ := e p
  cases d
  exact ⟨y,eq_of_heq q⟩

end
end WeakUnits.Cells.Native.Union
