module
public import WeakUnits.SelectionProducts
public import WeakUnits.IntrinsicBoundaryMatching

@[expose] public section

/-! # Reading a chosen layer as actual cells in any strictification -/
namespace WeakUnits.StrictTower.Globes.Selection
open Theta Theta.Site Theta.Strings Theta.Collapse Theta.Collapse.Wreath
open Cells
noncomputable section
variable {B : Type} {n : Nat} {S : Signature B n} {K : SetPre (theta 4)}
    {L : Layer S} {M : Layer L.next}

structure Reading (K : SetPre (theta 4)) (L : Layer S) where
  label : ∀ a, L.X a → K.obj (disk 4 n)
  inj : ∀ a, Function.Injective (label a)
  product : ∀ {i a b c} (p : S.P i a b c) x y,
    Joins 4 n i.val K (label a x) (label b y) (label c (L.op p x y))

def Adjacent (u : Reading K L) (v : Reading K M) : Prop :=
  ∀ ⦃p : L.Ends⦄ (a : M.X p) (e : Bool),
    K.res (face 4 n e) (v.label p a) = u.label p.wall (if e then p.tgt else p.src)

variable (u : Reading K L) (v : Reading K M) (X : Boundary.Realized K)

def value (a : B) (t : L.X a) := X.eval n (u.label a t)

theorem value_inj (a : B) : Function.Injective (value u X a) :=
  (X.eval_inj n).comp (u.inj _)

theorem boundary (h : Adjacent u v) {p : L.Ends} (a : M.X p) (e : Bool) :
    side 4 n e X.obj (value v X p a) = value u X p.wall (if e then p.tgt else p.src) :=
  (X.eval_side n e _).trans (congrArg (X.eval n) (h a e))

theorem mul (k : n ≤ 4) {i a b c} (p : S.P i a b c) (x : L.X a) (y : L.X b) :
    productAt 4 n i.val X.obj (value u X a x) (value u X b y)
      (value u X c (L.op p x y)) :=
  (X.eval_product k (S.below p)).mpr (u.product p x y)

theorem mul_iff (k : n ≤ 4) {i a b c} (p : S.P i a b c)
    (x : L.X a) (y : L.X b) (z : L.X c) :
    productAt 4 n i.val X.obj (value u X a x) (value u X b y) (value u X c z) ↔
      L.op p x y = z := by
  constructor
  · exact fun t => value_inj u X _ ((coherent k (S.below p)).unique (mul u X k p x y) t)
  rintro rfl
  exact mul u X k p x y

structure Embeds (u : Reading K L) (X : Boundary.Realized K) : Prop where
  separate : ∀ {a b} (x : L.X a) (y : L.X b), value u X a x = value u X b y → a = b
  full : ∀ {i : Fin 4} (h : i.val < n) {a b} (x : L.X a) (y : L.X b),
    endAt 4 n i.val h true X.obj (value u X a x) =
      endAt 4 n i.val h false X.obj (value u X b y) → ∃ c, S.P i a b c

theorem initial {O : Type} (v : Reading K (Cells.objects O)) : Embeds v X where
  separate _ _ _ := Subsingleton.elim _ _
  full h := False.elim (Nat.not_lt_zero _ h)

end
end WeakUnits.StrictTower.Globes.Selection
