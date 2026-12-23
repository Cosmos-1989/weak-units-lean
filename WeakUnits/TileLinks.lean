module
public import WeakUnits.TileCalculus

@[expose] public section

/-! # Boundaries, cancellation and functoriality for top cells -/
namespace WeakUnits.Tiles
noncomputable section

variable {G : Grid} {a b c k l r f g m n u v₁ w : G.Cell} {x y z : G.Obj}

namespace Link
variable (p : f ∶ a ⟹ b)
include p

theorem dom : Face a := by rw [← p.d]; exact G.dd _
theorem cod : Face b := by rw [← p.c]; exact G.dc _
theorem start : G.src f = G.src a := (G.sd f).symm.trans (congrArg G.src p.d)
theorem finish : G.tgt f = G.tgt a := (G.td f).symm.trans (congrArg G.tgt p.d)
theorem src : G.src b = G.src a := (congrArg G.src p.c.symm).trans ((G.sc f).trans p.start)
theorem tgt : G.tgt b = G.tgt a := (congrArg G.tgt p.c.symm).trans ((G.tc f).trans p.finish)
theorem symm : f⁻ ∶ b ⟹ a := ⟨(G.di f).trans p.c,(G.ci f).trans p.d⟩
theorem flip (q : g ∶ b ⟹ c) : G.c f = G.d g := p.c.trans q.d.symm
theorem left : a ≫ f = f := by rw [← p.d]; exact G.id_left f
theorem right : f ≫ b = f := by rw [← p.c]; exact G.id_right f
theorem undo : f ≫ f⁻ = a := (G.undo f).trans p.d
theorem redo : f⁻ ≫ f = b := (G.redo f).trans p.c

theorem h (q : g ∶ k ⟹ l) : f ⊠ g ∶ a ⊠ k ⟹ b ⊠ l := by
  constructor
  · rw [G.dh,p.d,q.d]
  rw [G.ch,p.c,q.c]
theorem v (q : g ∶ k ⟹ l) : f ◇ g ∶ a ◇ k ⟹ b ◇ l := by
  constructor
  · rw [G.dv,p.d,q.d]
  rw [G.cv,p.c,q.c]

theorem assoc (q : g ∶ b ⟹ c) (t : u ∶ c ⟹ k) :
    (f ≫ g) ≫ u = f ≫ g ≫ u := G.seq_assoc (p.flip q) (q.flip t)
theorem h_seq (q : g ∶ b ⟹ c) (s : u ∶ k ⟹ l) (t : v₁ ∶ l ⟹ r) :
    (f ≫ g) ⊠ (u ≫ v₁) = f ⊠ u ≫ g ⊠ v₁ := G.h_seq (p.flip q) (s.flip t)
theorem v_seq (q : g ∶ b ⟹ c) (s : u ∶ k ⟹ l) (t : v₁ ∶ l ⟹ r) :
    (f ≫ g) ◇ (u ≫ v₁) = f ◇ u ≫ g ◇ v₁ := G.v_seq (p.flip q) (s.flip t)

theorem cancel_left (q : g ∶ b ⟹ c) (t : u ∶ b ⟹ c) (e : f ≫ g = f ≫ u) : g = u := by
  have h := congrArg (fun z => f⁻ ≫ z) e
  change f⁻ ≫ f ≫ g = f⁻ ≫ f ≫ u at h
  rwa [← p.symm.assoc p q,← p.symm.assoc p t,p.redo,q.left,t.left] at h
theorem cancel_right (q : g ∶ c ⟹ a) (t : u ∶ c ⟹ a) (e : g ≫ f = u ≫ f) : g = u := by
  have h := congrArg (fun z => z ≫ f⁻) e
  change (g ≫ f) ≫ f⁻ = (u ≫ f) ≫ f⁻ at h
  rwa [q.assoc p p.symm,t.assoc p p.symm,p.undo,q.right,t.right] at h

theorem v_slide (q : g ∶ k ⟹ l) :
    f ◇ k ≫ b ◇ g = a ◇ g ≫ f ◇ l := by
  rw [← p.v_seq p.cod.link q.dom.link q,← p.dom.link.v_seq p q q.cod.link,
    p.right,q.left,p.left,q.right]
theorem h_slide (q : g ∶ k ⟹ l) :
    f ⊠ k ≫ b ⊠ g = a ⊠ g ≫ f ⊠ l := by
  rw [← p.h_seq p.cod.link q.dom.link q,← p.dom.link.h_seq p q q.cod.link,
    p.right,q.left,p.left,q.right]

end Link

end
end WeakUnits.Tiles
