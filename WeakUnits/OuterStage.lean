module
public import WeakUnits.OuterLabels

@[expose] public section

/-! # Simultaneous attachment of a family of outer horns -/
namespace WeakUnits.Rezk.Kan
open Tamsamani Transfer
noncomputable section
open Classical
universe u v w z
namespace MG
variable {m n k l a b : Nat} {p q r : Shape 1}
open CSS (row rowMap spine walking origin)
open Rows (act)
variable {Z : Space.{1} 1} {T : Space.{u} 0}
namespace Pin
open Repeat
variable {A B D : Space.{0} 1} {a : Hom (row 1) A} {b : Hom (row 1) B} {i : Hom A B}
variable {X Y : Space.{1} 1} {f : Hom X Y}
    {e : Hom (row 1) A} {v : Hom B Y}
variable {u : Hom A X} {C : Charts B}
namespace Stage
variable (d : Stage u f v i C m)

theorem Cell.agree {d : Stage u f v i C m} {s : Hom (row (m+2)) B} (w : Cell d s) {x : (row (m+2)).pt p k} {y}
    (t : d.lab.graph (s.app x) y) (h : Expansion e i C) (c : C m s) : w.fill.app x = y :=
  d.lab.unique (w.on_old x (fun j => h.new c x j ((d.dom _).mp ⟨_,t⟩))) t

def attach (h : Expansion e i C) (cells : ∀ s, C m s → Cell d s) : Label f v where
  graph x y := d.lab.graph x y ∨
    ∃ (s : Hom (row (m+2)) B) (c : C m s), ∃ t, s.app t = x ∧ (cells s c).fill.app t = y
  unique := by
    rintro p k x y z (j|⟨s,c,t,rfl,rfl⟩) (l|⟨r,q,u,l,rfl⟩)
    · exact d.lab.unique j l
    · subst x
      exact ((cells _ q).agree j h q).symm
    · exact (cells _ c).agree l h c
    by_cases v : Full t
    · obtain ⟨rfl,rfl⟩ := h.unique c q t u v l.symm
      rfl
    have g := (cells _ c).on_old t v
    exact ((cells _ q).agree (x := u) (l.symm ▸ g) h q).symm
  stable := by
    rintro p q k l a b x y (j|⟨s,c,t,rfl,rfl⟩)
    · exact .inl (d.lab.stable a b j)
    exact .inr ⟨s,c,_,s.nat a b t,(cells _ c).fill.nat a b t⟩
  valid := by
    rintro p k x y (t|⟨s,c,t,rfl,rfl⟩)
    · exact d.lab.valid t
    exact app_eq (cells _ c).ok t

def grow (h : Expansion e i C) (cells : ∀ s, C m s → Cell d s) : Stage u f v i C (m+1) where
  lab := d.attach h cells
  base x := .inl (d.base x)
  dom x := by
    constructor
    · rintro ⟨y,t|⟨s,c,j,rfl,rfl⟩⟩
      · rcases (d.dom _).mp ⟨_,t⟩ with h|⟨n,w,z⟩
        · exact .inl h
        exact .inr ⟨n,by omega,z⟩
      exact .inr ⟨m,by omega,s,c,j,rfl⟩
    rintro (⟨y,rfl⟩|⟨n,t,s,c,j,rfl⟩)
    · exact ⟨_,.inl (d.base y)⟩
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ t) with rfl|z
    · exact ⟨_,.inr ⟨s,c,j,rfl,rfl⟩⟩
    obtain ⟨y,e⟩ := (d.dom _).mpr (.inr ⟨_,z,s,c,j,rfl⟩)
    exact ⟨_,.inl e⟩

theorem advance (h : Expansion e i C) (w : Fixed e u)
    (k : ∀ s, C m s → Solve (hornEdge m) (incl (horn m)) f) :
    ∃ g : Stage u f v i C (m+1), d.lab.Le g.lab :=
  ⟨d.grow h (fun _ c => Classical.choice (d.cell h c w (k _ c))),fun j => .inl j⟩

end Stage

end Pin

end MG

end
end WeakUnits.Rezk.Kan
