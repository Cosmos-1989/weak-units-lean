module
public import WeakUnits.PlanarFold

@[expose] public section

/-! # Associativity and interchange suffice for descent on a closed class -/
namespace WeakUnits.Cells.Plane
open Native
variable {O : Type} {U : Layer (objects O).next} {V : Layer U.next}
noncomputable section


variable {G : U.Ends → Type} {R : Type}
    {x y z w t a b c u v : Tile G} {i : Fin 4}
open Expression

namespace PlanarFold
variable (F : PlanarFold G R)

variable {F} (d : F.Coherent)

theorem Coherent.assoc (d : F.Coherent) {i} (h : i = 0 ∨ i = 1) : F.Associative i := by
  rcases h with rfl|rfl
  · exact d.horizontal
  exact d.vertical

include d in
theorem descends {a} {x y : Term U.next G a} (e : Eqn x y)
    (h : F.scope (pack x)) : F.raw x = F.raw y := by
  induction e with
  | same => rfl
  | sym e ih => exact (ih ((pack_eq e).symm ▸ h)).symm
  | seq e _ u v => exact (u h).trans (v (pack_eq e ▸ h))
  | @cong _ _ _ _ p l _ k _ e g u v =>
    have r := Expression.join p l k
    have l := u (F.restrict h (.left r))
    have k := v (F.restrict h (.right r))
    rw [raw,raw,pack_eq (Eqn.cong p e g),pack_eq e,pack_eq g,l,k]
  | assoc p q r s x y z =>
    have e := pack_eq (Eqn.assoc p q r s x y z)
    have a := F.raw_join q _ _ h
    have b := F.raw_join s x (.mul r y z) (e ▸ h)
    have f := F.raw_join p x y (F.restrict h (.left a.prod))
    have g := F.raw_join r y z (F.restrict b.inside (.right b.prod))
    rw [← e] at b
    exact d.assoc (direction p) f a g b
  | exchange ij p q r s t u x y z w =>
    rcases direction p with rfl|rfl <;> rcases direction r with rfl|rfl
    · contradiction
    · contradiction
    · have e := pack_eq (Eqn.exchange ij p q r s t u x y z w)
      have a := F.raw_join r _ _ h
      have b := F.raw_join u (.mul s x z) (.mul t y w) (e ▸ h)
      have f := F.raw_join p x y (F.restrict h (.left a.prod))
      have g := F.raw_join q z w (F.restrict h (.right a.prod))
      have j := F.raw_join s x z (F.restrict b.inside (.left b.prod))
      have k := F.raw_join t y w (F.restrict b.inside (.right b.prod))
      rw [← e] at b
      exact d.interchange f g a j k b
    · contradiction

theorem represented (x : Tile G) : ∃ t : Term U.next G x.wall, pack t = x := by
  rcases x with ⟨w,x⟩
  exact Quotient.inductionOn x (fun t => ⟨t,rfl⟩)

def evaluate (F : PlanarFold G R) (x : Tile G) := F.raw (represented x).choose

theorem ok (h : F.scope x) : F.valid x (F.evaluate x) := by
  have e := (represented x).choose_spec
  exact (show F.valid (pack (represented x).choose) (F.evaluate x) from F.sound _ (e.symm ▸ h)) |>
    fun t => (congrArg (fun v => F.valid v (F.evaluate x)) e) ▸ t

include d
theorem on_raw {a} (x : Term U.next G a) (h : F.scope (pack x)) : F.evaluate (pack x) = F.raw x := by
  have e := (represented (pack x)).choose_spec
  have r : Quotient.mk (laws U.next G _) (represented (pack x)).choose = Quotient.mk _ x :=
    eq_of_heq (Piece.mk.inj e).2
  exact descends d (Quotient.exact r) (e.symm ▸ h)

theorem on_atom {a} (g : G a) (h : F.scope (Tile.symbol g)) :
    F.evaluate (Tile.symbol g) = F.atom g := on_raw d (.gen g) h

theorem on_product (p : Product (free U.next G) i x y z) (h : F.scope z) :
    F.Join i x y z (F.evaluate x) (F.evaluate y) (F.evaluate z) := by
  revert h
  cases p with
  | join p x y =>
    refine Quotient.inductionOn₂ x y fun a b h => ?_
    have e := F.raw_join p a b h
    rw [← on_raw d a (F.restrict h (.left e.prod)),← on_raw d b (F.restrict h (.right e.prod)),
      ← on_raw d _ h] at e
    exact e

end PlanarFold

end
end WeakUnits.Cells.Plane
