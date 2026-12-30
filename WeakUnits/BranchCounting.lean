module
public import WeakUnits.HorizontalComparison

@[expose] public section

/-! # Additive statistics on labelled planar words -/
namespace WeakUnits.Cells.Plane
open Native
variable {B O : Type} {d : Nat} {S : Signature B d} {A : Layer S} {i j : Fin 4}
    {U : Layer (objects O).next} {V : Layer U.next}
noncomputable section

variable {G : U.Ends → Type} {x y z t r s u v a b c f g l m : Tile G}
    (D : Widths U)

open Band

namespace Tile

abbrev symbol {w : U.Ends} (g : G w) : Tile G := ⟨w,includeGen U.next g⟩

theorem induction {F : Tile G → Prop}
    (base : ∀ {w : U.Ends} (g : G w), F (symbol g))
    (across : ∀ {x y z}, H x y z → F x → F y → F z)
    (down : ∀ {x y z}, Vt x y z → F x → F y → F z) (x : Tile G) : F x := by
  rcases x with ⟨a,x⟩
  induction x using Quotient.inductionOn with
  | _ t =>
    induction t with
    | gen g => exact base g
    | mul p x y hx hy =>
      rcases Expression.direction p with rfl|rfl
      · exact across (Expression.join p x y) hx hy
      exact down (Expression.join p x y) hx hy

end Tile

structure Weight (G : U.Ends → Type) where
  onGen : ∀ {w}, G w → Nat

namespace Weight
variable (W : Weight G) {w : U.Ends}

def raw : ∀ {a}, Term U.next G a → Nat
  | _,.gen g => W.onGen g
  | _,.mul _ x y => raw x + raw y

theorem invariant {r s : Term U.next G w} (q : Eqn r s) : W.raw r = W.raw s := by
  induction q with
  | same => rfl
  | sym _ e => exact e.symm
  | seq _ _ e f => exact e.trans f
  | cong _ _ _ e f => simp only [raw,e,f]
  | assoc => exact Nat.add_assoc _ _ _
  | exchange => exact Nat.add_add_add_comm _ _ _ _

def count (x : Tile G) : Nat := Quotient.lift W.raw (fun _ _ h => W.invariant h) x.val

theorem single (g : G w) : W.count (Tile.symbol g) = W.onGen g := rfl

theorem add (h : Product (free U.next G) i x y z) :
    W.count z = W.count x + W.count y := by
  cases h with | join p x y => exact Quotient.inductionOn₂ x y fun _ _ => rfl

def all (G : U.Ends → Type) : Weight G := ⟨fun _ => 1⟩

theorem total (x : Tile G) : (all G).count x = area x := by
  refine Tile.induction (F := fun x => (all G).count x = area x) (fun _ => rfl) ?_ ?_ x
  all_goals
    intro a b c p e f
    rw [(all G).add p,e,f]
    exact (p.count (Arity.freeArity _ _)).symm

end Weight

def unary (x : Tile G) := D.len x.src = 1 ∧ D.len x.tgt = 1

def branches (G : U.Ends → Type) : Weight G where
  onGen g := if D.len (Tile.symbol g).src = 1 ∧ D.len (Tile.symbol g).tgt = 1 then 0 else 1

abbrev number (x : Tile G) := (branches D G).count x

theorem number_add (h : Product (free U.next G) i x y z) :
    number D z = number D x + number D y := (branches D G).add h

theorem no_branch {w : U.Ends} (g : G w) : number D (Tile.symbol g) = 0 ↔ unary D (Tile.symbol g) := by
  simp only [number,Weight.single,branches,unary]
  split <;> simp_all

end
end WeakUnits.Cells.Plane
