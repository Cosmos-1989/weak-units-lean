module
public import WeakUnits.CartesianCellSquare

@[expose] public section

/-! # Surjectivity and injectivity on each fixed boundary after base change -/
namespace WeakUnits.Cells.BaseChange
open Theta.Indexed.Bundle (Total move packed)
open Step (nextMap)
variable {R S T U : Type} {d : Nat} {F : Signature R d} {G : Signature S d}
    {H : Signature T d} {K : Signature U d}
    {W : Layer F} {X : Layer G} {Y : Layer H} {Z : Layer K}
    {l : FaceMap F G} {r : FaceMap F H} {f : FaceMap G K} {g : FaceMap H K}

namespace Square
variable {p : Step f X Z} {q : Step g Y Z} (k : Square l r p q)

theorem along (b : U) (a : T) (e : b = g.map a)
    (s : Function.Surjective (q.val a)) (z : Z.X b) :
    ∃ y : Y.X a, (⟨b,z⟩ : Total Z) = move q ⟨a,y⟩ := by
  subst b
  obtain ⟨y,rfl⟩ := s z
  exact ⟨y,rfl⟩

theorem onto (s : ∀ a, Function.Surjective (q.val a)) (a) :
    Function.Surjective (k.fst.val a) := by
  intro x
  have e : f.map (l.map a) = g.map (r.map a) :=
    congrArg (fun t : Step.Bundle k.src Z => t.1.map a) k.comm
  obtain ⟨y,h⟩ := along _ _ e (s (r.map a)) (p.val _ x)
  obtain ⟨z,l,_⟩ := k.full a x y h
  exact ⟨z,l⟩

theorem injective (s : ∀ a, Function.Injective (q.val a)) (a) :
    Function.Injective (k.fst.val a) := by
  intro x y h
  apply k.joint a x y h
  apply s (r.map a)
  have e := k.at_pair a x
  rw [h] at e
  exact eq_of_heq (Sigma.mk.inj (e.symm.trans (k.at_pair a y))).2

def flip : Square r l q p where
  src := k.src
  fst := k.snd
  snd := k.fst
  comm := k.comm.symm
  full := by
    intro a x y e
    obtain ⟨z,h,l⟩ := k.full a y x e.symm
    exact ⟨z,l,h⟩
  joint a x y h e := k.joint a x y e h

end Square
end WeakUnits.Cells.BaseChange
