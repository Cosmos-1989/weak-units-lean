module
public import WeakUnits.OuterStage

@[expose] public section

/-! # Lifting along a countable filtration by paired simplices -/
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

variable {C : Charts B} {u : Hom A X}

namespace Stage
def tower (d : Stage u f v i C 0) (h : Expansion e i C) (w : Fixed e u)
    (k : ∀ m s, C m s → Solve (hornEdge m) (incl (horn m)) f) :
    ∀ m, Stage u f v i C m
  | 0 => d
  | m+1 => ((tower d h w k m).advance h w (k m)).choose

theorem mono (d : Stage u f v i C 0) (h : Expansion e i C) (w : Fixed e u)
    (k : ∀ m s, C m s → Solve (hornEdge m) (incl (horn m)) f) {m n : Nat}
    (l : m ≤ n) : (tower d h w k m).lab.Le (tower d h w k n).lab := by
  induction l with
  | refl => exact fun j => j
  | @step n _ ih =>
    intro p j x y b
    exact ((tower d h w k n).advance h w (k n)).choose_spec (ih b)

def limit (t : ∀ m, Stage u f v i C m)
    (l : ∀ {m n}, m ≤ n → (t m).lab.Le (t n).lab) : Label f v where
  graph x y := ∃ m, (t m).lab.graph x y
  unique := by
    rintro p k x y z ⟨m,j⟩ ⟨n,k⟩
    exact (t (max m n)).lab.unique (l (Nat.le_max_left _ _) j) (l (Nat.le_max_right _ _) k)
  stable := by
    rintro p q k n a b x y ⟨m,h⟩
    exact ⟨m,(t m).lab.stable a b h⟩
  valid := by
    rintro p k x y ⟨m,h⟩
    exact (t m).lab.valid h
end Stage

theorem Expansion.lift (h : Expansion e i C)
    (k : ∀ m s, C m s → Solve (hornEdge m) (incl (horn m)) f) :
    Solve e i f := by
  intro u v w y
  let d := Stage.initial h.mono y C
  let t := Stage.tower d h w k
  let r := Stage.limit t (Stage.mono d h w k)
  have total {p k} (x : B.pt p k) : ∃ y, r.graph x y := by
    obtain ⟨m,j⟩ := h.covers x
    obtain ⟨y,l⟩ := ((t m).dom x).mpr j
    exact ⟨y,m,l⟩
  let a : Hom B X := {
    app x := (total x).choose
    nat b s x := r.unique (total _).choose_spec (r.stable b s (total x).choose_spec) }
  exact ⟨a,Hom.ext fun x => r.unique (total _).choose_spec ⟨0,(t 0).base x⟩,
    Hom.ext fun x => r.valid (total x).choose_spec⟩

theorem Expansion.trivial (h : Expansion e i C)
    (k : ∀ m s, C m s → Trivial (forget (hornEdge m) (incl (horn m)) Z)) :
    Trivial (forget e i Z) :=
  (solve _ _ _).mpr fun U => h.lift (fun m s c => (solve _ _ _).mp (k m s c) U)

end Pin

end MG

end
end WeakUnits.Rezk.Kan
