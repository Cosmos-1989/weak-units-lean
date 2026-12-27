module
public import WeakUnits.OmittedVertex

@[expose] public section

/-! # All unions of extra faces away from the pivot preserve exactness -/

namespace WeakUnits.Rezk.Kan.MG.Inner
open Tamsamani Transfer
noncomputable section
open Classical
open CSS (row rowMap spine)
open PastingMonos (UnionSquare)
variable {m n k l r : Nat} {p q : Shape 1} {X : Space.{1} 1}
    {A B : Part (row n)} {S : Part (row m)} {c : Delta m n}
open Rows (skip)
open Pin (Miss)
variable {j : Fin (n+2)} {i : Fin (n+1)}

theorem add_face {J : Fin (n+2) → Prop} (h : J j) (i : Fin (n+1)) :
    Attach (thick ((skip j).app i) (without J j)) (thick ((skip j).app i) J) (skip j)
      (thick i (J ∘ (skip j).app)) where
  mono := skip_inj j
  old t r := r.imp id (fun ⟨b,u,v⟩ => ⟨b,u.1,v⟩)
  new t := .inr ⟨j,h,fun k => skip_ne j (t.app k)⟩
  hit {p k} t := by
    refine or_congr (cut_pre (p := p) (k := k) j i t) ?_
    constructor
    · rintro ⟨b,⟨l,z⟩,r⟩
      obtain ⟨u,rfl⟩ := preimage z
      exact ⟨u,l,(misses j t u).mp r⟩
    rintro ⟨u,l,r⟩
    exact ⟨_,⟨l,fun eq => skip_ne j u (congrArg Fin.val eq)⟩,(misses j t u).mpr r⟩
  all t r := by
    rcases r with r|⟨b,l,v⟩
    · exact .inl (.inl r)
    by_cases u : b = j
    · subst b
      exact .inr (Pin.Faces.factor j v)
    exact .inl (.inr ⟨b,⟨l,u⟩,v⟩)

theorem part_ext (A B : Part (row n)) (e : ∀ {p : Shape 1} {k} (x : Delta p.1 n),
    A.has (p := p) (k := k) x ↔ B.has (p := p) (k := k) x) : A = B := by
  cases A
  cases B
  congr
  exact funext fun p => funext fun k => funext fun x => propext (e (p := p) (k := k) x)

theorem thick_exact (d : CSS.Complete X) (i : Fin (n+1)) (J : Fin (n+1) → Prop)
    (h : ¬ J i) : Exact X (thick i J) := by
  induction n with
  | zero =>
    have eq : thick i J = cut i :=
      part_ext _ _ fun _ => ⟨fun _ => .inl (fun _ => by omega),Or.inl⟩
    rw [eq]
    exact cut_exact d i
  | succ n ih =>
    suffices ∀ r, (∀ j, J j → j.val < r) → Exact X (thick i J) from
      this (n+2) (fun j _ => j.isLt)
    intro r
    induction r generalizing J with
    | zero =>
      intro g
      have eq : thick i J = cut i :=
        part_ext _ _ fun _ => ⟨fun e => e.elim id (fun ⟨_,v,_⟩ => (Nat.not_lt_zero _ (g _ v)).elim),
          Or.inl⟩
      rw [eq]
      exact cut_exact d i
    | succ r ir =>
      intro g
      by_cases u : ∃ j, J j ∧ j.val = r
      · obtain ⟨j,v,rfl⟩ := u
        have p := ir (J := without J j) (fun w => h w.1)
          (fun y w => by have := g y w.1; have := w.2; omega)
        obtain ⟨l,rfl⟩ := preimage (show i ≠ j from fun e => h (e.symm ▸ v))
        exact (add_face v l).propagate d p (ih l _ h)
      exact ir J h (fun j v => Nat.lt_of_le_of_ne (Nat.le_of_lt_succ (g j v))
        (fun e => u ⟨j,v,e⟩))

end
end WeakUnits.Rezk.Kan.MG.Inner
