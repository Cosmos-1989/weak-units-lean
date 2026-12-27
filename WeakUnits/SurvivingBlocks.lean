module
public import WeakUnits.PartitionCuts

@[expose] public section

/-! # Restriction to a smaller slot deletes precisely the empty blocks -/

namespace WeakUnits.Cutting
open Join Orders CutMaps
noncomputable section
variable {E : Type} {R : E → E → Prop} {P Q S : E → Prop} {n m l : Nat}

namespace Ranked
variable {A B D : Ranked R P}

variable (A : Ranked R P) (h : Listed E) (j : ∀ x, Q x → P x)
open Join.Levels (mask crop)

def restrict : Ranked R Q := ofCuts h (crop j A.cuts)

theorem restrict_cuts : (A.restrict h j).cuts = crop j A.cuts := cuts_of _ _

def includeEvent (x : Subtype Q) : Subtype P := ⟨x.val,j x.val x.property⟩

theorem compare (x y : Subtype Q) :
    ((A.restrict h j).block x).val < ((A.restrict h j).block y).val ↔
    (A.block (includeEvent j x)).val < (A.block (includeEvent j y)).val := by
  rw [separates,separates,restrict_cuts]
  have e (p : E → Bool) (x : Subtype Q) : mask Q p x.val = p x.val := by
    simp only [mask,ite_eq_left x.property]
  constructor
  · rintro ⟨_,⟨_,p,hp,rfl⟩,u,v⟩
    exact ⟨p,hp,(e _ x).symm.trans u,(e _ y).symm.trans v⟩
  rintro ⟨p,hp,u,v⟩
  have a := (e p x).trans u
  have b := (e p y).trans v
  exact ⟨mask Q p,⟨⟨⟨x.val,x.property,a⟩,⟨y.val,y.property,b⟩⟩,p,hp,rfl⟩,a,b⟩

/-- The surviving blocks, listed in their original order. -/
def surviving (i : Fin (A.restrict h j).size) : Fin A.size :=
  A.block (includeEvent j ((A.restrict h j).onto i).choose)

theorem surviving_at (x : Subtype Q) :
    A.surviving h j ((A.restrict h j).block x) = A.block (includeEvent j x) := by
  let y := ((A.restrict h j).onto ((A.restrict h j).block x)).choose
  have e : (A.restrict h j).block y = (A.restrict h j).block x :=
    ((A.restrict h j).onto _).choose_spec
  apply Fin.ext
  apply Nat.le_antisymm
  · apply Nat.le_of_not_lt
    intro a
    have l := (A.compare h j x y).mpr a
    rw [e] at l
    exact Nat.lt_irrefl _ l
  apply Nat.le_of_not_lt
  intro a
  have l := (A.compare h j y x).mpr a
  rw [e] at l
  exact Nat.lt_irrefl _ l

theorem order_surviving (u v : Fin (A.restrict h j).size) :
    A.surviving h j u < A.surviving h j v ↔ u < v := by
  obtain ⟨x,rfl⟩ := (A.restrict h j).onto u
  obtain ⟨y,rfl⟩ := (A.restrict h j).onto v
  rw [surviving_at,surviving_at]
  exact (A.compare h j x y).symm

theorem survives (i : Fin A.size) :
    (∃ k, A.surviving h j k = i) ↔ ∃ x : Subtype P, Q x.val ∧ A.block x = i := by
  constructor
  · rintro ⟨k,rfl⟩
    exact ⟨_,((A.restrict h j).onto k).choose.property,rfl⟩
  rintro ⟨x,w,rfl⟩
  exact ⟨_,A.surviving_at h j ⟨x.val,w⟩⟩

theorem unit : A.restrict h (fun _ => id) = A := by
  apply cuts_injective
  rw [restrict_cuts,Levels.unit]

theorem compose (k : ∀ x, S x → Q x) :
    (A.restrict h j).restrict h k = A.restrict h (fun x e => j x (k x e)) := by
  apply cuts_injective
  rw [restrict_cuts,restrict_cuts,Levels.mul,restrict_cuts]

theorem restrict_mono (u : Refines A B) : Refines (A.restrict h j) (B.restrict h j) :=
  fun x y e => (B.compare h j x y).mpr (u _ _ ((A.compare h j x y).mp e))

end Ranked
end
end WeakUnits.Cutting
