module
public import WeakUnits.PositiveGrids

@[expose] public section

/-! # Closure of selected columns under every allowed product -/
namespace WeakUnits.Cells
open Theta Theta.Site Theta.Strings Theta.Collapse.Wreath Fibres
variable {B : Type} {n d : Nat} {S : Signature B d} {i j : Fin 4} {a b c : B}
open Theta.Positive
namespace Family
namespace Mark
variable {F : Family S (n+1)} {A : Layer S} (M : Mark F A) (G : Grids M.inside)
    {x y : (theta n).Obj} {X Y : Shape (theta n)}

theorem pull {p q : A.X a} (t : (homs (C := theta n) (F.nerve a)).obj y)
    {f : (theta n).hom x y} (h : (site n).has f) (u : M.Section G p q t) :
    M.Section G p q (x := x) ((homs (C := theta n) (F.nerve a)).res f t) := by
  obtain ⟨v,w,rfl⟩ := u
  exact ⟨(M.inside.nerve (Ends p q)).res f v,G.res f v h w,rfl⟩

theorem join (hd : d < 4) {p q r : A.X a}
    {t u : (homs (C := theta n) (F.nerve a)).obj x}
    (l : M.Section G p q t) (m : M.Section G q r u) :
    M.Section G p r (x := x) (product (F.spine_at a) t u) := by
  obtain ⟨v,g,rfl⟩ := l
  obtain ⟨w,h,rfl⟩ := m
  let i : Fin 4 := ⟨d,hd⟩
  have k : A.Join i (Ends p q) (Ends q r) (Ends p r) := .top (show i.val = d from rfl) p q r
  refine ⟨M.inside.act k v w,G.mul k v w g h,?_⟩
  exact (F.graph (x := x) (M.face.joint k) v w).2 rfl rfl rfl

theorem mult (h : S.P i a b c) {p q : A.X a} {r s : A.X b}
    {t : (homs (C := theta n) (F.nerve a)).obj x}
    {u : (homs (C := theta n) (F.nerve b)).obj x}
    (l : M.Section G p q t) (m : M.Section G r s u) :
    M.Section G (A.op h p r) (A.op h q s) (x := x) (F.act (x := susp x) h t u) := by
  obtain ⟨v,g,rfl⟩ := l
  obtain ⟨w,k,rfl⟩ := m
  have z : A.Join i (Ends p q) (Ends r s) (Ends (A.op h p r) (A.op h q s)) := .low h _ _ _ _
  exact ⟨M.inside.act z v w,G.mul z v w g k,(F.graph (x := x) (M.face.joint z) v w).1 h⟩

def productView (h : S.P i a b c) {t : (F.nerve a).obj X} {u : (F.nerve b).obj X}
    (p : M.View G a t) (q : M.View G b u) : M.View G c (X := X) (F.act h t u) where
  node j hj := A.op h (p.node j hj) (q.node j hj)
  vertex j hj := (F.natural (Strings.vertex X j hj) h t u).trans
    ((both (F.act h) (p.vertex j hj) (q.vertex j hj)).trans (M.mul _ _ _).symm)
  slot j := by
    erw [F.natural]
    exact M.mult G h (p.slot j) (q.slot j)

end Mark
end Family
end WeakUnits.Cells
