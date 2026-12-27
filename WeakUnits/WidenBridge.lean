module
public import WeakUnits.DisplacementBridge

@[expose] public section

/-! # Enlarging a displaced interval by an adjacent column -/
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

namespace Bridge
variable {s : Pivot G}

open Adjoin

theorem prepend (p : s.Bridge i j X B C F) (t : AddLeft a X Y) (u : AddLeft e B A)
    (v : Plain s.padding a) (h : Vt (later s.padding a) e d) :
    ∃ P Q, s.Bridge i j Y A P Q ∧ AddLeft (inlet s.padding a) C P ∧ AddLeft d F Q := by
  obtain ⟨l,r,k,g,b⟩ := p.left.prepend v t.side u.side h
  refine ⟨⟨l,C.mid,C.right⟩,⟨r,F.mid,F.right⟩,⟨p.gap,k,?_,?_,?_⟩,⟨g,rfl,rfl⟩,b,rfl,rfl⟩
  · rw [t.kept,u.kept]; exact p.right
  · rw [t.mid,u.mid]; exact p.mid
  rw [u.mid]; exact p.segment

theorem append (p : s.Bridge i j X B C F) (t : AddRight X a Y) (u : AddRight B e A)
    (v : Plain s.padding a) (h : Vt (later s.padding a) e d) :
    ∃ P Q, s.Bridge i j Y A P Q ∧ AddRight C (inlet s.padding a) P ∧ AddRight F d Q := by
  obtain ⟨l,r,k,g,b⟩ := p.right.append v t.side u.side h
  refine ⟨⟨C.left,C.mid,l⟩,⟨F.left,F.mid,r⟩,⟨p.gap,?_,k,?_,?_⟩,⟨rfl,rfl,g⟩,rfl,rfl,b⟩
  · rw [t.kept,u.kept]; exact p.left
  · rw [t.mid,u.mid]; exact p.mid
  rw [u.mid]; exact p.segment

theorem routed (p : s.Bridge (s.depthAt c) (s.depthAt b) X B C F)
    (u : X.Total a) (v : Vt a b c) (r : Subword c s.word) (k : s.active b) (t : s.route b B) :
    s.route c C := by
  unfold route
  rw [p.inputs_same.1,p.inputs_same.2.1]
  exact u.through p.aligned v (s.simple r) k t

theorem exists_for (v : Vt a b c) (r : Subword c s.word) (k : s.active b)
    (u : (s.filled (s.depthAt b) B).Total e) (t : s.route b B) (g : e.src = b.src) :
    ∃ X C F, X.Total a ∧ s.Bridge (s.depthAt c) (s.depthAt b) X B C F := by
  obtain ⟨X,y,q⟩ := cut_for_branch s.protectedPair v r u g ((s.route_filled _).mpr t)
  have e := (s.align_iff).mp q
  obtain ⟨l,r'⟩ := y.flanks e s.protectedPair s.M_pos v r k t
  obtain ⟨C,F,p⟩ := make e l r' (s.upper v r k)
  exact ⟨X,C,F,y,p⟩

end Bridge

end Pivot

end Ribbon

end
end WeakUnits.Cells.Plane
