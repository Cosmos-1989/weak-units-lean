module
public import WeakUnits.GridRecognition

@[expose] public section

/-! # Positive labels on the point and on suspension shapes -/
namespace WeakUnits.Cells
open Theta Theta.Site Theta.Strings Theta.Collapse.Wreath Fibres
variable {B : Type} {n d : Nat} {S : Signature B d} {i j : Fin 4} {a b c : B}
open Theta.Positive
namespace Family
namespace Mark
variable {F : Family S (n+1)} {A : Layer S} (M : Mark F A) (G : Grids M.inside)
    {x y : (theta n).Obj} {X Y : Shape (theta n)}

theorem point (h : d < 4) (p : A.X a) :
    (M.select G h).has (a := a) (x := (theta (n+1)).pt) (M.val p) := by
  refine ⟨fun _ _ => p,?_,fun j => Fin.elim0 j⟩
  intro i hi
  obtain rfl := Nat.eq_zero_of_le_zero hi
  exact (congrArg (fun f => (F.nerve a).res f (M.val p)) (vertex_pt (C := theta n))).trans
    ((F.nerve a).ident _)

theorem point_iff (h : d < 4) (v : F.vertices.X a) :
    (M.select G h).has (a := a) (x := (theta (n+1)).pt) v ↔ ∃ p : A.X a, M.val p = v := by
  constructor
  · rintro ⟨p⟩
    refine ⟨p.node 0 (Nat.zero_le _),(p.vertex _ _).symm.trans ?_⟩
    exact (congrArg (fun f => (F.nerve a).res f v) (vertex_pt (C := theta n))).trans
      ((F.nerve a).ident _)
  rintro ⟨p,rfl⟩
  exact M.point G h p

theorem column_single (t : (F.nerve a).obj (susp x)) :
    (F.nerve a).res (column (susp x) (0 : Fin 1)) t = t :=
  (congrArg (fun f => (F.nerve a).res f t) ((single _).trans (up_unit _))).trans
    ((F.nerve a).ident _)

theorem suspend (h : d < 4) {p q : A.X a} (t : (M.inside.nerve (Ends p q)).obj x)
    (u : G.has t) :
    (M.select G h).has (a := a) (x := susp x) t.val := by
  refine ⟨fun i _ => if i = 0 then p else q,?_,?_⟩
  · intro i hi
    rcases Nat.eq_or_lt_of_le (show i ≤ 1 from hi) with rfl|u
    · exact t.property.2
    obtain rfl := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ u)
    exact t.property.1
  intro j
  obtain rfl : j = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
  exact ⟨t,u,(column_single (F := F) (a := a) t.val).symm⟩

theorem suspend_iff (h : d < 4) (t : (homs (C := theta n) (F.nerve a)).obj x) :
    (M.select G h).has (a := a) (x := susp x) t ↔ ∃ p q : A.X a, M.Section G p q t := by
  constructor
  · rintro ⟨p⟩
    obtain ⟨v,u,e⟩ := p.slot (0 : Fin 1)
    exact ⟨_,_,v,u,e.trans (column_single (F := F) (a := a) t)⟩
  rintro ⟨a,b,v,u,rfl⟩
  exact M.suspend G h v u

end Mark
end Family
end WeakUnits.Cells
