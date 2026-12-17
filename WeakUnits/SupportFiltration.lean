module
public import WeakUnits.Supported

@[expose] public section

/-! # Adding the missing inert pieces, in order of size -/
namespace WeakUnits.Theta.Support.Region
open Site
variable {C : Cat} {x z : C.Obj} {S : Support C} {A B : Part (yo (C := C) z)}
    {n : Nat} (r : S.Region A B)

theorem distinct (p q : Cell S A B n) (f : C.hom x p.src) (g : C.hom x q.src)
    (u : ¬ (S.proper p.src).has f) (v : ¬ (S.proper q.src).has g)
    (e : C.mul f p.inc = C.mul g q.inc) :
    (⟨p,f⟩ : Σ t : Cell S A B n, C.hom x t.src) = ⟨q,g⟩ := by
  have k := p.toPiece.unique q.toPiece f g u v e
  cases p; cases q
  obtain ⟨rfl,h⟩ := Sigma.mk.inj k
  cases eq_of_heq h
  rfl

noncomputable def attach (r : S.Region A B) (n : Nat) :
    Attachment (layer S A B n) (layer S A B (n+1))
      (fun p : Cell S A B n => yo (C := C) p.src) (fun p => S.proper p.src) where
  atCell p := p.toPiece.chart
  old f h := h.imp_right (fun k => ⟨k.1,Nat.lt_succ_of_lt k.2⟩)
  land p f := by
    refine .inr ⟨B.stable f p.inside,?_⟩
    change S.size (S.image (C.mul f p.inc)) < n+1
    simp only [(S.post_inert f p.emb).1,← p.rank]
    exact Nat.lt_succ_of_le (S.image_le f)
  boundary p f := r.border p f
  cover := by
    intro y f big small
    have out : ¬ A.has f := fun k => small (.inl k)
    have t := big.resolve_left out
    have rank : S.size (S.image f) = n :=
      Nat.le_antisymm (Nat.le_of_lt_succ t.2) (Nat.le_of_not_gt fun k => small (.inr ⟨t.1,k⟩))
    have ng : ¬ S.globe (S.image f) := fun h => out (r.globes f ⟨h,t.1⟩)
    exact ⟨⟨⟨_,S.embed f,(S.spec f).2.1,rank,ng⟩,r.large f t.1,
      fun h => out ((Supported.iff_embed r.small f).mpr h)⟩,S.principal f,(S.spec f).2.2⟩
  separate := distinct

include r

theorem exact {T : Pre C}
    (h : ∀ n (p : Cell S A B n), Exact T (S.proper p.src) (full _)) : Exact T A B := by
  have aux (n) : Exact T A (layer S A B n) := by
    induction n with
    | zero => rw [start]; exact Exact.refl _ _
    | succ n ih => exact ih.trans ((r.attach n).exact (h n))
  have g := aux (S.size z + 1)
  rw [r.finish] at g
  exact g

theorem strict {K : SetPre C}
    (h : ∀ n (p : Cell S A B n), UniqueOn K (S.proper p.src) (full _)) :
    UniqueOn K A B := by
  have aux (n) : UniqueOn K A (layer S A B n) := by
    induction n with
    | zero => rw [start]; exact UniqueOn.refl _ _
    | succ n ih => exact ih.trans ((r.attach n).uniqueOn (h n))
  have g := aux (S.size z + 1)
  rw [r.finish] at g
  exact g

theorem from_segal {T : Pre C} (fib : Cylinders T) (segal : S.Segal T) :
    Exact T A B := r.exact fun _ p => S.proper_parts fib segal p.ng

end WeakUnits.Theta.Support.Region
