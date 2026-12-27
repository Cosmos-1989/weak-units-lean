module
public import WeakUnits.ParametricExtension

@[expose] public section

/-! # An edge of a complete Segal space lies on a walking isomorphism iff it is weak -/
namespace WeakUnits.Rezk.Kan
open Tamsamani Transfer
noncomputable section
open Classical
universe u v w z
namespace MG
variable {m n k l a b c : Nat} {p q r : Shape 1}
namespace Universal
open CSS (row spine walking origin)
variable {A B : Space.{u} 1} {D : Space.{v} 1} {Z : Space.{1} 1}
    {T : Space.{0} 0} {C : Ordinary.Relative.{1,0}}

theorem readWalk : Pin.walk.app (p := edge) (k := 0) (Delta.ident 1) = id := by
  funext i
  apply Fin.ext
  have w : i.val < 2 := i.isLt
  change i.val % 2 = i.val
  omega

theorem coherent_iff (d : CSS.Complete Z) {x : Z.pt edge 0} :
    Coherent Z x ↔ Weak Z x := by
  constructor
  · rintro ⟨g,rfl⟩
    have t := units_iff.mp (Pin.arrow_lands d ((name g).app (p := ()) (k := 0) PUnit.unit))
    exact (congrArg (fun u => Weak Z (g.app (p := edge) (k := 0) u)) readWalk).mp t
  intro h
  obtain ⟨s,r⟩ := section_of_lifts (Pin.gate_trivial d).lifts
  let t : (units Z).obj.pt () 0 := ⟨x,units_iff.mpr h⟩
  let f := s.app t
  let a : Hom CSS.walking (prod CSS.walking (simplex obj 0)) :=
    ⟨fun y => (y,Op.drop _,Delta.drop _),fun _ _ _ => rfl⟩
  refine ⟨a.comp f,?_⟩
  have l : Delta.drop 0 = Delta.ident 0 := Delta.ext fun _ => by omega
  refine Eq.trans ?_ (congrArg Subtype.val (r t))
  exact congrArg f.app (Prod.ext readWalk.symm (Prod.ext rfl l))

def Valid (g : Hom (Param (ordinary C) T) Z) :=
  ∀ x : Chain C 1, C.weak (x.arrow (Fin.le_last (Fin.last 0).castSucc)) →
    ∀ t : T.pt () 0, Coherent Z (g.app (x,t))

theorem lands (d : CSS.Complete Z) (g : Hom (Param (ordinary C) T) Z) (h : Valid g) :
    Lands (selected (marks C) Z) (enclose g) := by
  intro p k y x j i
  exact (coherent_iff d).mp (h x j (T.res () (Delta.point i) y))

theorem valid {i : Hom (ordinary C) D} (d : CSS.Complete Z)
    (h : ∀ x, marks C x → Weak D (i.app x)) (f : Hom (Param D T) Z) :
    Valid ((tensorMap i T).comp f) := by
  intro x e t
  let u : Hom D (Param D T) := {
    app := fun {_ k} y => (y,T.res () (Delta.drop k) t)
    nat := fun _ s y => Prod.ext rfl (T.comp () () s (Delta.drop _) t).symm }
  have q : T.res (p := ()) () (Delta.drop 0) t = t := by
    rw [← Delta.to_zero (Delta.ident 0)]
    exact T.ident t
  apply (coherent_iff d).mpr
  exact (congrArg (fun r => Weak Z (f.app (p := edge) (k := 0) (i.app x,r))) q).mp
    ((h x e).map (u.comp f))

end Universal

end MG

end
end WeakUnits.Rezk.Kan
