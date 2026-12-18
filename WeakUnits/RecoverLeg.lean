module
public import WeakUnits.NerveSquares

@[expose] public section

/-! # Reading a natural weak comparison off a vertical nerve homotopy -/
namespace WeakUnits.Coreflection
open Ordinary CutMaps Rezk Tamsamani
universe u v w z
variable {D : Ordinary.Relative.{w,z}} {F G : RelFun D D}

namespace Recovery
open CutMaps.Nerve (ordinal)
variable (one : ∀ x, D.weak (D.one x))

variable (H : VerticalHomotopy (nerveMap F) (nerveMap G))

def sweep {n : Nat} (A : Block D 1 n) : Block D 1 n :=
  H.hom.app (p := (n,())) (k := 1) (Delta.ident 1,A)

theorem at_zero {n} (A : Block D 1 n) :
    pull (ordinalMap (Delta.point 0)) (same _) (sweep H A) =
      send F (pull (ordinalMap (Delta.point 0)) (same _) A) :=
  (H.hom.nat (p := (n,())) (q := (n,())) (k := 0) (l := 1)
    (Op.ident _) (Delta.point 0) (Delta.ident 1,A)).symm.trans
      (H.start (p := (n,())) (k := 0) (pull (ordinalMap (Delta.point 0)) (same _) A))

theorem at_one {n} (A : Block D 1 n) :
    pull (ordinalMap (Delta.point 1)) (same _) (sweep H A) =
      send G (pull (ordinalMap (Delta.point 1)) (same _) A) :=
  (H.hom.nat (p := (n,())) (q := (n,())) (k := 0) (l := 1)
    (Op.ident _) (Delta.point 1) (Delta.ident 1,A)).symm.trans
      (H.finish (p := (n,())) (k := 0) (pull (ordinalMap (Delta.point 1)) (same _) A))

theorem side_natural (A : Block D 1 1) (i : Fin 2) :
    pull (same _) (ordinalMap (Delta.point i)) (sweep H A) =
      sweep H (pull (same _) (ordinalMap (Delta.point i)) A) :=
  (H.hom.nat (p := (0,())) (q := (1,())) (k := 1) (l := 1)
    (Delta.point i,()) (Delta.ident 1) (Delta.ident 1,A)).symm

theorem cast_arrow (e : Edge D) {x y : D.Obj} (u : e.a = x) (v : e.b = y)
    (h : D.weak e.arrow) : ∃ f : D.Hom x y, D.weak f ∧ e = ⟨x,y,f⟩ := by
  cases u
  cases v
  exact ⟨_,h,rfl⟩

theorem extract (x : D.Obj) : ∃ f : D.Hom (F.obj x) (G.obj x),
    D.weak f ∧ column (sweep H (vertex one x)) = ⟨_,_,f⟩ :=
  cast_arrow _
    (congrArg (fun t : Block D 0 0 => t.val.atPos (0 : Fin 1) (0 : Fin 1))
      (at_zero H (vertex one x)))
    (congrArg (fun t : Block D 0 0 => t.val.atPos (0 : Fin 1) (0 : Fin 1))
      (at_one H (vertex one x)))
    ((sweep H (vertex one x)).property (s := (0 : Fin 2)) (t := (1 : Fin 2))
      (show (0 : Fin 2) ≤ 1 by decide) (0 : Fin 1))

noncomputable def recover :
    Leg (restrict F (fun _ => True)) (restrict G (fun _ => True)) where
  atObj x := (extract one H x).choose
  we x := (extract one H x).choose_spec.1
  square e _ := by
    have h := rectangle (sweep H (horizontal one e))
    rw [at_zero,at_one,side_natural,side_natural] at h
    change Square (D := D) ⟨_,_,F.map e.arrow⟩ (column (sweep H (vertex one e.b)))
      (column (sweep H (vertex one e.a))) ⟨_,_,G.map e.arrow⟩ at h
    conv at h => arg 2; rw [(extract one H e.b).choose_spec.2]
    conv at h => arg 3; rw [(extract one H e.a).choose_spec.2]
    exact h.eq

end Recovery

/-- A vertical homotopy is exactly as strong, for existence purposes, as
a natural transformation whose components are all weak. -/
theorem nerve_homotopy_iff (laws : WeakLaws D) (one : ∀ x, D.weak (D.one x)) :
    Nonempty (VerticalHomotopy (nerveMap F) (nerveMap G)) ↔
    Nonempty (Leg (restrict F (fun _ => True)) (restrict G (fun _ => True))) :=
  ⟨fun ⟨h⟩ => ⟨Recovery.recover one h⟩,fun ⟨l⟩ => ⟨bisimplicial l laws⟩⟩

end WeakUnits.Coreflection
