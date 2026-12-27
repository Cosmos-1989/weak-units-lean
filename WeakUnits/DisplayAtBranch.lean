module
public import WeakUnits.WidenBridge

@[expose] public section

/-! # Extraction at the letter and the two vertical rules -/
namespace WeakUnits.Cells.Plane
open Native
variable {O : Type} {U : Layer (objects O).next} {V : Layer U.next}
noncomputable section


namespace Ribbon
open PathCode Paths Paths.Shield Triple
variable {E : (objects O).Ends → Type} {G K : (paths E).Ends → Type}
    {x y z a b c u v w : Tile G} {R : Amount G}
    {i j k m n : Nat} {l r t : Flank G} {A B C F P Q T L J : Triple (Adjoin G)}
    {d e g f h : Tile (Adjoin G)}

namespace Pivot
variable (s : Pivot G) {X Y Z W : Triple G}

structure Display (G : (paths E).Ends → Type) where
  frame : Triple (Adjoin G)
  value : Tile (Adjoin G)
  rest : Tile (Adjoin G)

structure Good (x : Tile G) (p : Display G) : Prop where
  route : s.route x p.frame
  assembled : (s.filled (s.depthAt x) p.frame).Total p.value
  cut : Vt p.value p.rest (s.subst.act x)

structure Push (a : Tile G) (p q : Display G) : Prop where
  frame : q.frame = p.frame
  rest : Vt p.rest (s.subst.act a) q.rest

structure Rise (a b c : Tile G) (p q : Display G) (d : Tile (Adjoin G)) : Prop where
  rows : ∃ X F, X.Total a ∧ F.Total d ∧ s.Bridge (s.depthAt c) (s.depthAt b) X p.frame q.frame F
  rest : Vt d p.rest q.rest

variable {s : Pivot G} {p q r t u₁ u₂ w₁ w₂ p₁ p₂ q₁ q₂ r₁ r₂ : Display G}
open Adjoin

theorem Good.active (h : s.Good x p) : s.active x :=
  AtInputs.occurs h.route ((widths E).pos _)

theorem Good.equal (h : s.Good x p) (k : s.Good x q) (a : p.frame = q.frame)
    (b : p.rest = q.rest) : p = q := by
  have d := h.assembled
  rw [a] at d
  have t := d.unique k.assembled
  cases p; cases q; cases a; cases b; cases t; rfl

theorem base_image (s : Pivot G) :
    s.subst.act (Tile.symbol s.first.2) =
      Back.cap s.label (s.padding.outlet s.first) (Tile.symbol (old s.first.2)) := by
  obtain ⟨_,f,g⟩ := made s.padding s.first.2
  have u : s.padding.inlet s.first = 0 := Shield.initial _ _ _ _ _
  change Front (ink s.first false) _ (s.padding.inlet s.first) _ at f
  rw [u] at f
  cases f.unique .zero
  exact g.eq_cap

theorem base (s : Pivot G) (h : Subword (Tile.symbol s.first.2) s.word) :
    ∃ p, s.Good (Tile.symbol s.first.2) p := by
  let a := Tile.symbol (old s.first.2)
  let x := Tile.symbol s.first.2
  have j : s.depthAt x < s.padding.outlet s.first :=
    Nat.lt_of_lt_of_le (s.height_bound h).2 (s.protectedPair.output_free _)
  obtain ⟨d,k⟩ := Sheet.exists_sheet s.label 0 a.tgt (s.depthAt x) (Nat.sub_pos_of_lt j)
  refine ⟨⟨⟨none,a,none⟩,Back.cap s.label (s.depthAt x) a,d⟩,
    AtInputs.atom _ s.first,Total.single _,?_⟩
  rw [s.base_image]
  exact Back.segment j k

theorem push (h : Vt a b c) (f : Subword c s.word) (w : s.Good a p) :
    ∃ q, s.Good c q ∧ s.Push b p q := by
  obtain ⟨r,t,u⟩ := v_assoc w.cut (s.subst.products h)
  have v : s.depthAt c = s.depthAt a := height_down h s.protectedPair.simple f w.active
  refine ⟨⟨p.frame,p.value,r⟩,⟨AtInputs.below h (s.simple f) w.active w.route,?_,u⟩,rfl,t⟩
  rw [v]
  exact w.assembled

theorem rise (h : Vt a b c) (f : Subword c s.word) (w : s.Good b p) :
    ∃ q d, s.Good c q ∧ s.Rise a b c p q d := by
  obtain ⟨X,C,F,u,k⟩ := Bridge.exists_for h f w.active w.assembled w.route w.cut.vertical.1.symm
  obtain ⟨d,g,y,t,r,v,e⟩ := k.fill u w.assembled
  obtain ⟨z,a',p'⟩ := v_assoc e (v.unassoc w.cut (s.subst.products h))
  exact ⟨⟨C,d,z⟩,g,⟨k.routed u h f w.active w.route,t,p'⟩,⟨X,F,u,r,k⟩,a'⟩

end Pivot

end Ribbon

end
end WeakUnits.Cells.Plane
