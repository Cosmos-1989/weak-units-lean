module
public import WeakUnits.ConnectedStrings

@[expose] public section

/-! # Lifting a positive diagram along its unique summand -/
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

theorem lift_string (c : Total j) {i : I} {a : C i} {t : Shape (theta n)}
    (x : String V.system ((f i).map a) t)
    (e : tag (f := f) (A := A) (x.node 0 (Nat.zero_le _)) = ⟨i,a⟩) :
    ∃ y : String (U i).system a t,
      String.map (p := put s A i) (j i).onNerve y = x := by
  have r (k : Nat) (hk : k ≤ t.len) :=
    put_of_tag (A := A) (f := f) (i := i) (a := a) (x.node k hk) ((connected c x k hk).trans e)
  obtain ⟨u,h⟩ : ∃ u : ∀ k, k ≤ t.len → (A i).X a,
      x.node = fun k hk => (At.put (f := f) (A := A) i a (u k hk)) :=
    ⟨fun k hk => (r k hk).choose,funext fun k => funext fun hk => (r k hk).choose_spec⟩
  clear r e
  cases x with
  | mk v z =>
    change v = _ at h
    subst v
    have w (l : Fin t.len) := c.onto (origin_injective s A) (t.slot l) i
      (bd (A := A i) (a := a) (u l.val (Nat.le_of_lt l.isLt)) (u (l.val+1) l.isLt)) (z l)
    exact ⟨⟨u,fun l => (w l).choose⟩,String.ext (fun _ _ => rfl)
      (fun l => heq_of_eq (w l).choose_spec)⟩

theorem total_step (c : Total j) (h : d < w) :
    Total (U := fun i => Tower.step h (A i) (U i)) (V := .step h (layer s A) V)
      (f := f) (fun i => Strict.step (put s A i) (j i)) := by
  intro t b x
  change String V.system b t at x
  generalize e : x.node 0 (Nat.zero_le _) = v
  change At f A b at v
  cases v with
  | put i a z =>
    obtain ⟨y,k⟩ := lift_string c (i := i) (a := a) x
      (congrArg (tag (A := A) (f := f)) e)
    exact ⟨i,a,y,rfl,heq_of_eq k⟩

end
end WeakUnits.Cells.Native.Union
