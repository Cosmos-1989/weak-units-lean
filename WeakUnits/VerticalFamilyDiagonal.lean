module
public import WeakUnits.LayerwiseResolution
public import WeakUnits.FamilyAdjunction
public import WeakUnits.MappingDetection

@[expose] public section

/-! # The vertical diagonal preserves equivalences on layers, with arbitrary parameters -/

namespace WeakUnits.Rezk.Kan
open Tamsamani Transfer
noncomputable section
namespace MG
open Axis
variable {T U : Space.{1} 2} {Z : Space.{1} 1} {K : Space.{1} 0}

abbrev over (T : Space.{1} 2) (K : Space.{1} 0) := prod T (vert 2 K)

def raise (g : Hom K (MapSpace (face ver T) Z)) :
    Hom K (MapSpace T (resolution ver Z)) :=
  enclose (extend ver (T := over T K) (unpack g))

def lower (g : Hom K (MapSpace T (resolution ver Z))) :
    Hom K (MapSpace (face ver T) Z) :=
  enclose (reduce ver (T := over T K) (unpack g))

theorem lower_raise (g : Hom K (MapSpace (face ver T) Z)) :
    lower (raise g) = g := by
  unfold lower raise
  rw [unpack_enclose]
  erw [reduce_extend ver (T := over T K)]
  exact enclose_unpack _

theorem lower_homotopic {a b : Hom K (MapSpace T (resolution ver Z))} (e : Homotopic a b) :
    Homotopic (lower a) (lower b) :=
  (reduce_path ver (T := over T K) e.unpacked).enclosed

theorem raise_homotopic {a b : Hom K (MapSpace (face ver T) Z)} (e : Homotopic a b) :
    Homotopic (raise a) (raise b) :=
  (extend_path ver (T := over T K) e.unpacked).enclosed

theorem lower_natural (f : Hom T U) (g : Hom K (MapSpace U (resolution ver Z))) :
    lower (g.comp (restrict f _)) = (lower g).comp (restrict (faceMap ver f) Z) := rfl

theorem raise_natural (f : Hom T U) (g : Hom K (MapSpace (face ver U) Z)) :
    raise (g.comp (restrict (faceMap ver f) Z)) = (raise g).comp (restrict f _) := by
  unfold raise
  rw [unpack_comp,← enclose_comp]
  apply congrArg enclose
  apply Hom.ext
  intro p k x
  apply Hom.ext
  intro q l y
  exact congrArg (fun v => (unpack g).app (p := q) (k := l)
    (v,K.res () y.2.2 x.2)) (f.nat (join y.1 y.2.1) y.2.2 x.1)

theorem diagonal_restrict {f : Hom T U} (h : ∀ m, Invertible (Rows.level f m))
    (d : Fibrant Z) : Invertible (restrict (faceMap ver f) Z) := by
  have v := layerwise_restrict h (fibrant ver d)
  apply of_test
  · intro K a
    obtain ⟨s,_,r⟩ := v
    refine ⟨lower ((raise a).comp s),?_⟩
    have p := lower_homotopic (r.symm.pre (raise a))
    change Homotopic (lower (((raise a).comp s).comp (restrict f _))) (lower (raise a)) at p
    rw [lower_raise] at p
    rw [← lower_natural]
    exact p
  intro K a b e
  have p := raise_homotopic e
  rw [raise_natural,raise_natural] at p
  have k := lower_homotopic (v.reflect p)
  rw [lower_raise,lower_raise] at k
  exact k

end MG
end
end WeakUnits.Rezk.Kan
