module
public import WeakUnits.NativeRealization
public import WeakUnits.HomLabelling

@[expose] public section

/-! # An explicit image description in a larger strict unital nerve -/
namespace WeakUnits.Cells
open Theta Theta.Site Theta.Strings Theta.Collapse.Wreath Fibres
variable {B C : Type} {n d : Nat} {S : Signature B d} {T : Signature C d}
    {f : FaceMap S T} {i j : Fin 4} {a b c : B}
noncomputable section

open Theta.Positive Family
namespace Native
variable {N : System S (site n)} {F : Family S n} {G : Grids F}

structure Image (N : System S (site n)) {F : Family S n} (G : Grids F) where
  out : ∀ {a x}, (N.atShape x).X a → (F.nerve a).obj x
  inj : ∀ {a x}, Function.Injective (@out a x)
  good : ∀ {a x} (r : (N.atShape x).X a), G.has (out r)
  onto : ∀ {a x} (t : (F.nerve a).obj x), G.has t → ∃ r, out r = t
  natural : ∀ {a x y} (g : (theta n).hom x y) (p : (site n).has g) (r : (N.atShape y).X a),
    out ((N.pull g p).val a r) = (F.nerve a).res g (out r)
  mul : ∀ {x i a b c} (p : S.P i a b c) (r : (N.atShape x).X a) (s : (N.atShape x).X b),
    out ((N.atShape x).op p r s) = F.act p (out r) (out s)

namespace Image
variable (u : Image N G)

def map (a : B) : Mor (N.space a) (G.diagrams a) where
  val _ := ⟨fun r => ⟨u.out r,u.good r⟩,fun _ _ => rfl⟩
  natural g p r := Subtype.ext (u.natural g p r)

def inverse (a : B) : Mor (G.diagrams a) (N.space a) where
  val _ := ⟨fun r => (u.onto _ r.property).choose,fun _ _ => rfl⟩
  natural g p r := by
    apply u.inj
    exact (u.onto _ (G.res g _ p r.property)).choose_spec.trans
      ((congrArg ((F.nerve _).res g) (u.onto _ r.property).choose_spec.symm).trans
        (u.natural g p _).symm)

theorem left (a : B) : (u.map a).seq (u.inverse a) = (N.space a).id := by
  apply Mor.ext
  exact fun _ _ t => u.inj (u.onto _ (u.good t)).choose_spec

theorem right (a : B) : (u.inverse a).seq (u.map a) = (G.diagrams a).id := by
  apply Mor.ext
  exact fun _ _ t => Subtype.ext (u.onto _ t.property).choose_spec

def ground (F : Family S 0) : Image (constant F.vertices (site 0)) (Grids.all F) where
  out t := t
  inj e := e
  good _ := trivial
  onto t _ := ⟨t,rfl⟩
  natural := by
    intro a x y g p t
    cases x
    cases y
    cases g
    exact ((F.nerve _).ident _).symm
  mul _ _ _ := rfl

end Image

end Native
end
end WeakUnits.Cells
