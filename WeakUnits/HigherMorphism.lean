module
public import WeakUnits.FamilyMorphism

@[expose] public section

/-! # Passage to hom nerves preserves every product in the selected families -/
namespace WeakUnits.Cells
open Theta Theta.Site Theta.Strings Theta.Collapse.Wreath Fibres
variable {B C : Type} {n d : Nat} {S : Signature B d} {T : Signature C d}
    {f : FaceMap S T} {i j : Fin 4} {a b c : B}
noncomputable section

namespace Family.Morphism
variable {F : Family S (n+1)} {G : Family T (n+1)}
    {U : Layer S} {V : Layer T}
    (m : Morphism f F G) (l : Step (FaceMap.ident S) U F.vertices)
    (r : Step (FaceMap.ident T) V G.vertices) (v : Step f U V)
    (e : ∀ a t, (m.app a).app (l.val a t) = r.val _ (v.val a t))
    {x : (theta n).Obj} {u w z : U.Ends}

def inner (m : Morphism f F G) (l : Step (FaceMap.ident S) U F.vertices)
    (r : Step (FaceMap.ident T) V G.vertices) (v : Step f U V)
    (e : ∀ a t, (m.app a).app (l.val a t) = r.val _ (v.val a t)) (u : U.Ends) :
    NatMap (F.higher (l.next.map u)) (G.higher (r.next.map (v.next.map u))) where
  app {x} t := ⟨(m.app u.wall).app t.val,
    ((m.app _).natural (source x) _).symm.trans
      ((congrArg _ t.property.1).trans (e _ _)),
    ((m.app _).natural (target x) _).symm.trans
      ((congrArg _ t.property.2).trans (e _ _))⟩
  natural h t := Subtype.ext ((m.app _).natural (up h) t.val)

theorem inner_product (h : U.Join i u w z) (p : F.Arrow x (l.next.map u))
    (q : F.Arrow x (l.next.map w)) :
    (m.inner l r v e z).app (F.multiply (l.next.joint h) p q) =
      G.multiply (r.next.joint (v.next.joint h))
        ((m.inner l r v e u).app p) ((m.inner l r v e w).app q) := by
  apply Subtype.ext
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ (U.bound h)) with k|k
  · exact (congrArg ((m.app z.wall).app (x := susp x)) (F.lower_value _ k p q)).trans
      ((m.preserves (F.wall (l.next.joint h) k) _ _).trans
        (G.lower_value (r.next.joint (v.next.joint h)) k ((m.inner l r v e u).app p)
          ((m.inner l r v e w).app q)).symm)
  cases h with
  | low h => exact (Nat.ne_of_lt (S.below h) k).elim
  | @top t y a b c =>
    let h : U.Join i _ _ _ := .top t a b c
    have s := Triangle.of_product (F.spine_at y) (x := x) (a := p.val) (b := q.val)
      (p.property.2.trans q.property.1.symm)
    exact (congrArg ((m.app y).app (x := susp x)) ((F.graph (l.next.joint h) p q).2 t rfl rfl)).trans
      (((s.map (m.app y)).value (G.spine_at _)).symm.trans
        ((G.graph (r.next.joint (v.next.joint h))
          ((m.inner l r v e _).app p) ((m.inner l r v e _).app q)).2 t rfl rfl).symm)

def higher (m : Morphism f F G) (l : Step (FaceMap.ident S) U F.vertices)
    (r : Step (FaceMap.ident T) V G.vertices) (v : Step f U V)
    (e : ∀ a t, (m.app a).app (l.val a t) = r.val _ (v.val a t)) :
    Morphism v.next (F.next.pull l.next) (G.next.pull r.next) :=
  ⟨m.inner l r v e,fun h => m.inner_product l r v e h⟩
end Family.Morphism
end
end WeakUnits.Cells
