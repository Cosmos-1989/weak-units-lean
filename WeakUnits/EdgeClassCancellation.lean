module
public import WeakUnits.TestedLocalization
public import WeakUnits.TwoStepChain
public import WeakUnits.HomotopyOnTuples

@[expose] public section

/-! # A weak edge in a Segal triangle identifies the classes of the other two edges -/
namespace WeakUnits.Rezk.Kan.MG.Closure
open Tamsamani Transfer
open Ordinary (Relative RelFun DiagramInverses Zigzag)
open Rows (act)
noncomputable section
variable {C D : Relative.{1,0}} {A B Z : Space.{1} 1}
    {i : Hom (ordinary C) A} {j : Hom (ordinary D) B}
    {a b c : C.Obj} {f : C.Hom a b} {g : C.Hom b c}

open Repeat (weakEdge cross low high dup)

theorem skip_pair (e : Fin 2) (d : CSS.Complete Z) (x : Z.pt (2,()) 0)
    (h : Weak Z ((act Z (Repeat.cross e)).app (p := ()) x)) :
    cls Z (p := edge) ((act Z (low e)).app (p := ()) x) =
      cls Z (p := edge) ((act Z (high e)).app (p := ()) x) := by
  let t : (weakEdge e Z).obj.pt () 0 := ⟨x,units_iff.mpr h⟩
  obtain ⟨v,p⟩ := Repeat.collapse e d (saturation d) (incl (weakEdge e Z))
    (fun u => u.property)
  have l := (p.post (act Z (low e))).vertex_classes t
  have r := (p.post (act Z (high e))).vertex_classes t
  have m : (act Z (low e)).app ((act Z (dup e)).app (v.app t)) =
      (act Z (high e)).app ((act Z (dup e)).app (v.app t)) := by
    exact (Rows.act_comp Z (low e) (dup e) (v.app t)).trans
      ((congrArg (fun a => (act Z a).app (v.app t))
        ((Repeat.dup_low e).trans (Repeat.dup_high e).symm)).trans
          (Rows.act_comp Z (high e) (dup e) (v.app t)).symm)
  exact l.trans ((congrArg (cls (n := 0) (layer Z 1) (p := ())) m).trans r.symm)

def tested (i : Hom (ordinary C) A) (f : C.Hom a b) : Prop :=
  Weak A (i.app (p := edge) (k := 0) (segment (A := C) f))

abbrev side (f : C.Hom a b) (g : C.Hom b c) (e : Delta 1 2) :=
  ((Triangle.chain (C := C) f g).pull e).arrow (by decide : (0 : Fin 2) ≤ 1)

theorem sides (d : CSS.Complete A) (f : C.Hom a b) (g : C.Hom b c) (e : Fin 2)
    (h : tested i (side (C := C) f g (Repeat.cross e))) :
    tested i (side (C := C) f g (low e)) ↔ tested i (side (C := C) f g (high e)) := by
  let t := Triangle.chain (C := C) f g
  let y := i.app (p := (2,())) (k := 0) t
  have p (e : Delta 1 2) : (act A e).app (p := ()) y =
      i.app (p := edge) (k := 0) (segment (A := C) ((t.pull e).arrow (by decide : (0 : Fin 2) ≤ 1))) := by
    rw [recover]
    exact (i.nat (p := edge) (q := (2,())) (e,()) (Delta.ident 0) t).symm
  have k : Weak A ((act A (Repeat.cross e)).app (p := ()) y) := by rw [p]; exact h
  have u := skip_pair _ d y k
  rw [p,p] at u
  exact ⟨fun v => Weak.move v u,fun v => Weak.move v u.symm⟩

theorem right (d : CSS.Complete A) (h : tested i g) :
    tested i f ↔ tested i (C.mul f g) :=
  sides d f g 1 h

theorem left (d : CSS.Complete A) (h : tested i f) :
    tested i g ↔ tested i (C.mul f g) :=
  (sides d f g 0 h).symm

theorem identities (i : Hom (ordinary C) A) (x : C.Obj) : tested i (C.one x) := by
  let v : Chain C 0 := ⟨fun _ => x,fun _ => C.one x,fun _ => rfl,fun _ _ => C.left _⟩
  have w : Weak (ordinary C) (identity (ordinary C) v) := ⟨v,rfl⟩
  have p : segment (A := C) (C.one x) = identity (ordinary C) v :=
    recover (identity (ordinary C) v)
  unfold tested
  rw [p]
  exact w.map i

end
end WeakUnits.Rezk.Kan.MG.Closure
