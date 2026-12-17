module
public import WeakUnits.StrictExtension
public import WeakUnits.ProperParts

@[expose] public section

/-! # Filtration of an arbitrary union of inert representables

A subobject is supported if it contains the least inert subpasting
supporting each of its sections. Below a fixed shape, two nested
supported subobjects with the same globes differ by attachments
of nonglobes along their proper parts.
-/
namespace WeakUnits.Theta.Support
open Site
variable {C : Cat} {x z : C.Obj} (S : Support C) {A B D : Part (yo (C := C) z)}

def Supported (A : Part (yo (C := C) z)) :=
  ∀ {x} (f : C.hom x z), A.has f → A.has (S.embed f)

theorem self_image (f : C.hom x z) (k : S.active f) : S.image f = z := by
  have t := (S.image_factor k (S.inert_id _)).1
  rw [C.right] at t
  exact t

/-- Inert subobjects appear with their whole representable. -/
theorem embed_eq {f : C.hom x z} (k : S.inert f) :
    S.image f = x ∧ HEq (S.embed f) f := by
  have t := S.image_factor (S.active_id x) k
  rw [C.left] at t
  exact ⟨t.1,t.2.2⟩

theorem core_supported (z) : S.Supported (S.core z) := by
  intro x f h
  change S.globe (S.image (S.embed f))
  rw [(S.embed_eq (S.spec f).2.1).1]
  exact h

theorem full_supported (z) : S.Supported (full (yo z)) := fun _ _ => trivial

variable {S}
theorem Supported.inter (h : S.Supported A) (k : S.Supported B) : S.Supported (A.inter B) :=
  fun f t => ⟨h f t.1,k f t.2⟩

theorem Supported.union (h : S.Supported A) (k : S.Supported B) : S.Supported (A.union B) :=
  fun f t => t.imp (h f) (k f)

theorem Supported.iff_embed (h : S.Supported A) (f : C.hom x z) :
    A.has f ↔ A.has (S.embed f) := by
  refine ⟨h f,fun k => ?_⟩
  exact (congrArg A.has (S.spec f).2.2) ▸ A.stable (S.principal f) k

theorem Supported.at_inert (h : S.Supported A) {w} {g : C.hom w z}
    (k : S.inert g) (f : C.hom x w) (t : S.active f) :
    A.has (C.mul f g) ↔ A.has g := by
  rw [h.iff_embed]
  obtain ⟨e,_,p⟩ := S.image_factor t k
  exact (show ∀ {y} (a : C.hom y z), y = w → HEq a g → (A.has a ↔ A.has g) by
    rintro _ _ rfl r
    rw [eq_of_heq r]) _ e p

structure Region (S : Support C) (A B : Part (yo (C := C) z)) : Prop where
  small : S.Supported A
  large : S.Supported B
  inc : Below A B
  globes : Below ((S.core z).inter B) A

namespace Region
variable (r : S.Region A B)

noncomputable def layer (S : Support C) (A B : Part (yo (C := C) z)) (n : Nat) :
    Part (yo z) where
  has f := A.has f ∨ (B.has f ∧ S.size (S.image f) < n)
  stable f g h := h.imp (fun a => A.stable f a)
    (fun k => ⟨B.stable f k.1,Nat.lt_of_le_of_lt (S.pre_le f g) k.2⟩)

theorem start (A B : Part (yo (C := C) z)) : layer S A B 0 = A :=
  Part.ext fun _ => ⟨fun h => h.elim id (fun k => (Nat.not_lt_zero _ k.2).elim),.inl⟩

include r in
theorem finish : layer S A B (S.size z + 1) = B :=
  Part.ext fun f => ⟨fun h => h.elim (r.inc f) And.left,fun t =>
    .inr ⟨t,Nat.lt_succ_of_le (S.image_le f)⟩⟩

structure Cell (S : Support C) (A B : Part (yo (C := C) z)) (n : Nat) extends S.Piece z n where
  inside : B.has inc
  outside : ¬ A.has inc

variable {n : Nat}

include r in
theorem border (p : Cell S A B n) (f : C.hom x p.src) :
    (layer S A B n).has (C.mul f p.inc) ↔ (S.proper p.src).has f := by
  change (A.has _ ∨ (B.has _ ∧ S.size (S.image (C.mul f p.inc)) < n)) ↔ _
  simp only [(S.post_inert f p.emb).1,← p.rank]
  constructor
  · rintro (k|k)
    · apply (S.proper_iff f).mpr
      exact fun a => p.outside ((Supported.at_inert r.small p.emb f a).mp k)
    exact k.2
  exact fun k => .inr ⟨B.stable f p.inside,k⟩

end Region
end WeakUnits.Theta.Support
