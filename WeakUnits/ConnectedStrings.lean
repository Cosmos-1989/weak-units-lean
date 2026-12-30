module
public import WeakUnits.DisjointOrigins

@[expose] public section

/-! # One summand for all vertices of a positive wreath diagram -/
namespace WeakUnits.Cells.Native.Union
open Tower (Strict)
noncomputable section
variable {I B : Type} {d w n : Nat} {C : I → Type}
    {S : ∀ i, Signature (C i) d w} {T : Signature B d w}
    {f : ∀ i, FaceMap (S i) T} {A : ∀ i, Layer (S i)}
open Theta Theta.Site Theta.Strings Theta.Collapse.Wreath Theta.Positive
variable {s : Separated f}
variable {U : ∀ i, Tower w (A i).next n} {V : Tower w (layer s A).next n}
    {j : ∀ i, Strict (node s A i) (U i) V}

def tag {b : B} (x : At f A b) : Σ i, C i :=
  let u := unpack (f := f) (A := A) ⟨b,x⟩
  ⟨u.1,u.2.1⟩

theorem same_tag (c : Total j) {b : B} (x y : (layer s A).X b)
    (t : (theta n).Obj) (z : (V.system.atShape t).X (bd x y)) :
    tag (f := f) (A := A) x = tag (f := f) (A := A) y := by
  obtain ⟨i,⟨a,u,v⟩,_,h,_⟩ := c t _ z
  exact (congrArg (fun e : (layer s A).Ends => tag (f := f) (A := A) e.src) h).symm.trans
    (congrArg (fun e : (layer s A).Ends => tag (f := f) (A := A) e.tgt) h)

theorem connected (c : Total j) {b : B} {t : Shape (theta n)}
    (x : String V.system b t) (k : Nat) (hk : k ≤ t.len) :
    tag (f := f) (A := A) (x.node k hk) =
      tag (f := f) (A := A) (x.node 0 (Nat.zero_le _)) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    exact (same_tag c _ _ (t.slot ⟨k,hk⟩) (x.cell ⟨k,hk⟩)).symm.trans
      (ih (Nat.le_of_lt hk))

theorem put_of_tag {i : I} {a : C i} (x : At f A ((f i).map a))
    (e : tag x = ⟨i,a⟩) : ∃ v, x = At.put i a v := by
  suffices h : ∀ (b : B) (y : At f A b), tag y = ⟨i,a⟩ →
      ∃ v, HEq y (At.put (f := f) (A := A) i a v) from by
    obtain ⟨v,w⟩ := h _ x e
    exact ⟨v,eq_of_heq w⟩
  intro b y u
  cases y with
  | put l t z =>
    change (⟨l,t⟩ : Σ i, C i) = ⟨i,a⟩ at u
    cases u
    exact ⟨z,HEq.rfl⟩

end
end WeakUnits.Cells.Native.Union
