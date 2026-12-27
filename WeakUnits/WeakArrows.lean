module
public import WeakUnits.DiagonalContraction

@[expose] public section

/-! # Every map out of the classifying diagram carries marked arrows to identity components -/
namespace WeakUnits.Rezk.Kan
open Tamsamani Transfer
noncomputable section
open Classical
universe u v w z
namespace MG
variable {m n k l a b c : Nat} {p q r : Shape 1}
open Axis
open CutMaps.Nerve (ordinal)
open Ordinary (Relative RelFun)
variable {C D : Relative.{1,0}} {Z : Space.{1} 1} {K : Space.{1} 0}

theorem weak_all (h : Ids C) {x : Chain C 1} (e : marked x) {i j : Fin 2} (d : i ≤ j) :
    C.weak (x.arrow d) := by
  by_cases w : i = j
  · subst j
    exact (congrArg C.weak (x.unit i)).mpr (h _)
  have l : i = 0 := by omega
  have r : j = 1 := by omega
  subst i j
  exact e

def turn (i j : Fin 2) : Fin 2 := if i.val = 0 then 0 else j

theorem turn_mono {i j u v : Fin 2} (a : i ≤ u) (b : j ≤ v) : turn i j ≤ turn u v := by
  unfold turn
  split <;> split <;> omega

def square (h : Ids C) {x : Chain C 1} (e : marked x) : Grid C (ordinal 1) (ordinal 1) :=
  ⟨⟨fun i j => x.point (turn i j),fun a b => x.arrow (turn_mono a b),fun _ _ => x.unit _,
    fun _ _ _ _ => x.law _ _⟩,fun _ _ => weak_all h e _⟩

theorem image (h : Ids C) {x : Chain C 1} (e : marked x) :
    Weak (nerve C) (column h x 0) :=
  ⟨column h (x.pull (Delta.point 0)) 0,same_class (X := nerve C) (p := edge) (square h e) 1 0⟩

def Inverts (g : Hom (family (ordinary C) K) Z) :=
  ∀ (x : Chain C 1), marked x → ∀ t : K.pt () 0, Weak Z (g.app (x,t))

theorem inverts (h : Ids C) (a : Hom (family (nerve C) K) Z) :
    Inverts ((withParam (includeNerve h) K).comp a) := by
  intro x he t
  let i : Hom (nerve C) (family (nerve C) K) := {
    app := fun {_ k} y => (y,K.res () (Delta.drop k) t)
    nat := fun _ s y => Prod.ext rfl (K.comp () () s (Delta.drop _) t).symm }
  have e := (image h he).map (i.comp a)
  have eq : K.res () (Delta.drop 0) t = t := by
    rw [← Delta.to_zero (Delta.ident 0)]
    exact K.ident t
  exact (congrArg (fun u => Weak Z (a.app (p := edge) (k := 0) (column h x 0,u))) eq).mp e

theorem on_diagonal (g : Hom (family (ordinary C) K) Z) (e : Inverts g) :
    Lands (arrows Z) (extend hor (T := parameters C K) ((withParam (diagonal C) K).comp g)) := by
  intro p k x f i j
  let y := read (pull (ordinalMap f) (ordinalMap (stay i)) x.1)
  have v : marked y := x.1.property (f.mono 0 1 (by decide)) i
  exact e y v (K.res () (Delta.point j) x.2)

end MG

end
end WeakUnits.Rezk.Kan
