module
public import WeakUnits.WidenOuter

@[expose] public section

/-! # Consecutive positive output intervals of one labelled operation -/
namespace WeakUnits.Cells.Plane
open Native
variable {B O : Type} {d : Nat} {S : Signature B d} {A : Layer S}
    {U : Layer (objects O).next} {V : Layer U.next}
noncomputable section

namespace Ribbon
open PathCode
variable {E : (objects O).Ends → Type} {G K : (paths E).Ends → Type}
    {u v w : Piece (paths E)} {x y z : Tile K} {i j m n : Nat}

namespace Back
variable {L : Nat → Ink K} {a b c d e : Tile K} {k : Nat}

def cap (L : Nat → Ink K) (i : Nat) (x : Tile K) := (exists_tile L x i).choose

theorem capped (L : Nat → Ink K) (i : Nat) (x : Tile K) : Back L x i (cap L i x) :=
  (exists_tile L x i).choose_spec

theorem eq_cap (p : Back L x i y) : y = cap L i x := p.unique (capped L i x)

theorem cap_zero (L : Nat → Ink K) (x : Tile K) : cap L 0 x = x :=
  (eq_cap (.zero : Back L x 0 x)).symm

theorem prepend (p : Vt a b c) (v : Back L b i d) : Vt a d (cap L i c) := by
  cases v with
  | zero =>
    rw [cap_zero]
    exact p
  | add s h =>
    obtain ⟨_,w⟩ := Product.down (p.vertical.2.1.trans h.vertical.1.symm)
    have t := p.unassoc h w
    rw [← p.vertical.2.2] at s
    have e := Back.eq_cap (Back.add s t)
    exact e ▸ w

theorem higher (p : Back L x i y) (s : Sheet L 0 x.tgt i m a) (t : Vt y a b) :
    Back L x (i+m) b := by
  cases p with
  | zero =>
    rw [Nat.zero_add m]
    exact .add s t
  | add s' v =>
    obtain ⟨_,g,k⟩ := v_assoc v t
    have q := s'.stack (by rw [Nat.zero_add i]; exact s) g
    exact .add q k

theorem segment (p : i < j) (h : Sheet L 0 x.tgt i (j-i) a) :
    Vt (cap L i x) a (cap L j x) := by
  have r := capped L i x
  obtain ⟨b,t⟩ := Product.down (r.ends.2.trans h.src.symm)
  have v := r.higher h t
  rw [Nat.add_sub_of_le (Nat.le_of_lt p)] at v
  exact v.eq_cap ▸ t

theorem compose (p : i < j) (q : j < k)
    (s : Sheet L 0 w i (j-i) a) (t : Sheet L 0 w j (k-j) b) :
    ∃ c, Vt a b c ∧ Sheet L 0 w i (k-i) c := by
  obtain ⟨_,v⟩ := Product.down (s.tgt.trans t.src.symm)
  refine ⟨_,v,?_⟩
  have e := s.stack (by rw [Nat.add_sub_of_le (Nat.le_of_lt p)]; exact t) v
  rw [show j-i+(k-j) = k-i by omega] at e
  exact e

end Back

end Ribbon

end
end WeakUnits.Cells.Plane
