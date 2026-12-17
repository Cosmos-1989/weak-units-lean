module
public import WeakUnits.PowerPullback

@[expose] public section

/-! # The presheaf with assigned lower skeleton

For a labelling of a discrete nerve the right factor is the right extension
of its lower-dimensional restriction. Here we allow both inputs to vary
simplicially, with no fibrancy hypotheses on either of them.
-/
namespace WeakUnits.Theta
open Site
open Pasting (Simp Sub PartialMap)
variable {C D : Cat} {S : Support C} {d : Height S} {H : Reduction C D}
    {z : C.Obj} {X Y : Pre C} {A : Part (yo (C := C) z)}
    {P : Simp} {U V : Sub P}

namespace Height
variable (d : Height S)

noncomputable def fixed (a : Transform Y X) := pullback (d.unit X) (d.map a)

noncomputable def forget (a : Transform Y X) : Transform (d.fixed a) X :=
  pullback.fst _ _

noncomputable def skeleton (a : Transform Y X) : Transform (d.fixed a) (d.right Y) :=
  pullback.snd _ _

theorem fixed_square (a : Transform Y X) :
    (d.forget a).thenMap (d.unit X) = (d.skeleton a).thenMap (d.map a) :=
  pullback.square _ _

noncomputable def whole (p : Label (d.sk z) (power X U)) :
    Label (full (yo z)) (power (d.right X) U) :=
  d.inflate (p.restr (Part.snd _ _))

theorem whole_unit (p : Label (full (yo z)) (power X U)) :
    d.whole (p.restr (top _)) = p.post ((d.unit X).power U) := d.inflate_unit p

theorem whole_restr (p : Label (d.sk z) (power X U)) (A : Part (yo z)) :
    (d.whole p).restr (top A) = d.inflate (p.restr (Part.snd _ _)) := rfl

end Height

namespace Basis
variable (b : Basis d H) {a : Transform Y X}
include b

theorem whole_inj : Function.Injective (d.whole (z := z) (X := X) (U := U)) :=
  fun {_ _} e => Label.ext fun f h => Label.at_eq (b.inflate_inj e) f ⟨trivial,h⟩

omit b in
noncomputable def lowerAll (b : Basis d H) (q : Label (full (yo z)) (power (d.right Y) U)) :
    Label (d.sk z) (power Y U) :=
  (b.extract q).restr (fun _ h => ⟨trivial,h⟩)

theorem whole_lowerAll (q : Label (full (yo z)) (power (d.right Y) U)) :
    d.whole (b.lowerAll q) = q := b.inflate_extract q

theorem coherence (p : Label A (power (d.fixed a) V)) :
    (p.post ((d.forget a).power V)).restr (A.fst (d.sk z)) =
      (b.extract (p.post ((d.skeleton a).power V))).post (a.power V) := by
  apply b.inflate_inj
  rw [d.inflate_unit,d.inflate_map,b.inflate_extract]
  exact pullback.projects p

theorem coherence_all (q : Label (full (yo z)) (power (d.fixed a) U)) :
    (q.post ((d.forget a).power U)).restr (top (d.sk z)) =
      (b.lowerAll (q.post ((d.skeleton a).power U))).post (a.power U) :=
  Label.ext fun f h => Label.at_eq (b.coherence q) f ⟨trivial,h⟩

theorem compare {p : Label A (power (d.fixed a) V)}
    {q : Label (full (yo z)) (power (d.fixed a) U)}
    {i : Pasting.Below U V} (e : p.post (test (d.fixed a) i) = q.restr (top A)) :
    (b.extract (p.post ((d.skeleton a).power V))).post (test Y i) =
      (b.lowerAll (q.post ((d.skeleton a).power U))).restr (A.snd (d.sk z)) := by
  apply b.inflate_inj
  exact (congrArg (fun t => Label.post t (test (d.right Y) i))
    (b.inflate_extract (p.post ((d.skeleton a).power V)))).trans
    ((congrArg (fun t => Label.post t ((d.skeleton a).power U)) e).trans
      (congrArg (fun t => Label.restr t (top A))
        (b.whole_lowerAll (q.post ((d.skeleton a).power U))).symm))

end Basis
end WeakUnits.Theta
