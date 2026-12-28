module
public import WeakUnits.PreparedReflection
public import WeakUnits.FullTupleRange

@[expose] public section

/-! # Fixed fibres of full small subspaces and their large images -/
namespace WeakUnits.Rezk.Kan.Basis
open Tamsamani Transfer
open Classical
noncomputable section
universe u v w z
variable {n m k l : Nat} {p q r : Shape n}
  {X : Space.{u} n} {Y : Space.{v} n} {B : Space.{w} n} {f : Hom X Y}

variable {A D : Space.{0} 1} {T Z : Space.{1} 1}
open TupleFrame (enlarge leave)


open Line (Prepared present tipsIn tipsOut line)
open Theta.Positive.Unital.Change (tips)

theorem prepared_fibrant (h : Prepared (present A)) (a : Tuple A m) : Fibrant (fibre A a) :=
  retract_fibrant (tipsIn a) (tipsOut a) rfl
    (kan_space (Pasting.Over.kan (tips (present A) (line m)) (h.vertices _) a))

/-- A full subspace contains every simplex all of whose vertices lie
in it, here expressed on the fixed-vertex fibres. -/
structure FullModel (j : Hom A T) : Prop where
  mono : Mono j
  prepared : Prepared (present A)
  full : ∀ {m} (a : Tuple A m) {p k} (t : (fibre T (fun i => j.app (a i))).pt p k),
    (range j).has t.val

namespace FullModel
variable {j : Hom A T} (h : FullModel j)
include h

theorem iso (a : Tuple A m) :
    ∃ g, (fibreNat j a).comp g = Hom.id _ ∧ g.comp (fibreNat j a) = Hom.id _ :=
  (h.mono.tuple a).inverse_maps (fun t => h.mono.tuple_range t (h.full a t))

theorem fibrant (a : Tuple A m) : Fibrant (fibre T (fun i => j.app (a i))) := by
  obtain ⟨g,_,r⟩ := h.iso a
  exact retract_fibrant g (fibreNat j a) r (prepared_fibrant h.prepared a)

theorem transfer (a : Tuple A m) :
    ∃ v : Hom (fibre T (fun i => j.app (a i)))
        (fibre (Stage.obj (range j)) (fun i => (Stage.seed j).app (a i))),
      Invertible v ∧ v.comp (fibreNat (Stage.inj (range j)) _) =
        fibreNat (CSS.unit T) (fun i => j.app (a i)) := by
  obtain ⟨g,l,r⟩ := h.iso a
  have t : Invertible g :=
    ⟨fibreNat j a,by rw [r]; exact .refl _,by rw [l]; exact .refl _⟩
  refine ⟨g.comp (fibreNat (Stage.seed j) a),
    t.comp ((Stage.reflects h.mono).prepared_fixed h.prepared a),?_⟩
  exact congrArg (fun k => Hom.comp k (fibreNat (CSS.unit T) _)) r

end FullModel

end
end WeakUnits.Rezk.Kan.Basis
