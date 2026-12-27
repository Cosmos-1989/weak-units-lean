module
public import WeakUnits.DecoratedFragments

@[expose] public section

/-! # The paper's lexicographic grade on arbitrary words including repeated labels -/

namespace WeakUnits.Cells.Plane.Paths.Arms
open Native Band Panel
variable {O : Type} {U : Layer (objects O).next} {D : Widths U}
    {G K : U.Ends → Type} {x y z u v w : Tile G}
    {α β γ δ : Sigma G} {i j k : Nat} {l m n : List (Sigma G)}
noncomputable section

open Wiring.Address

theorem erase_cost (D : Widths U) (a : Tile (Tagged G)) :
    exterior D ((erase G).act a) = exterior D a :=
  natural D (G := Tagged G) (K := G) (fun _ a => a.1) a

theorem count_label (D : Widths U) (a : Tile G) :
    number D (label D a) = number D a :=
  (branches_erase D (label D a)).symm.trans (congrArg (number D) (forget D a))

theorem branchless (h : number D x = 0) : exterior D x = 0 :=
  no_branches ((count_label D x).trans h)

theorem subword (p : Subword x y) (e : number D x = number D y) :
    exterior D x ≤ exterior D y := by
  obtain ⟨b,q,rfl⟩ := to_parts (projection D G) p (assigned D y).choose_spec.choose_spec
  have s : Simple (label D y) := simple_named (distinct D _)
  rw [erase_cost,on_simple D (s.subword q)]
  exact monotone q s ((branches_erase D b).symm.trans (e.trans (count_label D y).symm))

theorem strict (p : Subword x y) (e : number D x = number D y)
    (h : Seamless y) (t : 0 < number D y) (n : x ≠ y) : exterior D x < exterior D y := by
  obtain ⟨b,q,rfl⟩ := to_parts (projection D G) p (assigned D y).choose_spec.choose_spec
  have s : Simple (label D y) := simple_named (distinct D _)
  rw [erase_cost,on_simple D (s.subword q)]
  change Subword b (label D y) at q
  apply strictly_less q s ((branches_erase D b).symm.trans (e.trans (count_label D y).symm))
  · exact (erase G).seamless (by rw [forget]; exact h)
  · rw [count_label]; exact t
  rintro rfl
  exact n (forget D y)

def grade (D : Widths U) (x : Tile G) : Rank := (number D x,exterior D x,area x)

theorem grade_less (D : Widths U) (p : Subword x y) (a : area x < area y) :
    order (grade D x) (grade D y) := by
  unfold grade
  rcases Nat.eq_or_lt_of_le (show number D x ≤ number D y from p.nonincrease _) with b|b
  · rw [b]
    apply Prod.Lex.right
    rcases Nat.eq_or_lt_of_le (subword p b) with c|c
    · rw [c]; exact .right _ a
    exact .left _ _ c
  exact .left _ _ b

open Theta.Positive.PureSite Native.FreeSource Native.Diagram
variable {p q : Alphabet.Word (two G)}

theorem grade_factor (D : Widths U) (v : Term.Factor (pureNerve (two G)) q p) :
    order (grade D (readDisk q)) (grade D (readDisk p)) :=
  grade_less D (Fragment.factor v) (Fragment.less v)

theorem grade_after (a : Tile K) (v : Term.Factor (pureNerve (two G)) q p)
    (s : Seamless (readDisk p)) (h : 0 < number D (readDisk p))
    (b : number D (readDisk p) = number D a) (c : exterior D (readDisk p) ≤ exterior D a) :
    order (grade D (readDisk q)) (grade D a) := by
  have u := Fragment.factor v
  unfold grade
  rcases Nat.eq_or_lt_of_le (u.nonincrease (branches D G)) with e|e
  · have l := strict u e s h (fun k => Nat.ne_of_lt (Fragment.less v) (congrArg area k))
    change number D _ = number D _ at e
    rw [e,b]
    exact .right _ (.left _ _ (Nat.lt_of_lt_of_le l c))
  exact .left _ _ (Nat.lt_of_lt_of_eq e b)

end
end WeakUnits.Cells.Plane.Paths.Arms
