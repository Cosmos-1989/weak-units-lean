module
public import WeakUnits.FreeGlobularSource

@[expose] public section

/-! # Globular products with their boundaries included in the cell type -/
namespace WeakUnits.Cells.Plane
open Native
variable {B O : Type} {d : Nat} {S : Signature B d} {A : Layer S} {i j : Fin 4}
    {U : Layer (objects O).next} {V : Layer U.next}
noncomputable section

/-- An individual cell with all its boundary data. -/
structure Piece (A : Layer S) where
  wall : B
  val : A.X wall

/-- The partial product. Neither identities nor a value on unmatched
    boundaries are included. -/
inductive Product (A : Layer S) (i : Fin 4) : Piece A → Piece A → Piece A → Prop
  | join {a b c : B} (p : S.P i a b c) (x : A.X a) (y : A.X b) :
    Product A i ⟨a,x⟩ ⟨b,y⟩ ⟨c,A.op p x y⟩

abbrev H (a b c : Piece A) := Product A 0 a b c
abbrev Vt (a b c : Piece A) := Product A 1 a b c

variable {a b c x y z t u v w : Piece A}

namespace Product

theorem unique (p : Product A i x y z) (q : Product A i x y t) : z = t := by
  cases p with
  | join p =>
    cases q with
    | join q => cases S.unique p q; rfl

theorem assoc (p : Product A i x y a) (q : Product A i a z b)
    (s : Product A i y z c) : Product A i x c b := by
  cases p with
  | join p x y =>
    cases q with
    | join q _ z =>
      cases s with
      | join s =>
        obtain ⟨_,r,t⟩ := S.triple p s
        cases S.unique r q
        have e := A.laws.1 p q s t x y z
        dsimp only at e
        rw [e]
        exact .join t _ _

theorem unassoc (p : Product A i x y a) (s : Product A i y z c)
    (t : Product A i x c b) : Product A i a z b := by
  cases p with
  | join p x y =>
    cases s with
    | join s _ z =>
      cases t with
      | join t =>
        obtain ⟨_,q,r⟩ := S.triple p s
        cases S.unique r t
        have e := A.laws.1 p q s t x y z
        dsimp only at e
        rw [← e]
        exact .join q _ _

theorem interchange (ij : i < j) (p : Product A j x y a) (q : Product A j z t b)
    (r : Product A i a b c) (s : Product A i x z u) (f : Product A i y t v) :
    Product A j u v c := by
  cases p with
  | join p x y =>
    cases q with
    | join q z t =>
      cases r with
      | join r =>
        cases s with
        | join s =>
          cases f with
          | join f =>
            obtain ⟨_,l,k⟩ := S.rect ij p q s f
            cases S.unique l r
            have e := A.laws.2 ij p q r s f k x y z t
            dsimp only at e
            rw [e]
            exact .join k _ _

theorem exchange (ij : i < j) (p : Product A j x y a) (q : Product A j z t b)
    (s : Product A i x z u) (f : Product A i y t v) (r : Product A j u v c) :
    Product A i a b c := by
  cases p with
  | join p x y =>
    cases q with
    | join q z t =>
      cases s with
      | join s =>
        cases f with
        | join f =>
          cases r with
          | join r =>
            obtain ⟨_,k,l⟩ := S.rect ij p q s f
            cases S.unique l r
            have e := A.laws.2 ij p q k s f r x y z t
            dsimp only at e
            rw [← e]
            exact .join k _ _

theorem count (p : Product A i x y z) (r : Arity A) :
    r.count z.val = r.count x.val + r.count y.val := by
  cases p with | join h => exact r.sum h _ _

end Product

end
end WeakUnits.Cells.Plane
