module
public import WeakUnits.TileFrameFull

@[expose] public section

/-! # Full faithfulness on isomorphisms of a fixed factor -/
namespace WeakUnits.Tiles
open Ordinary
noncomputable section

variable {A B C : Category.{0,0}} {a b c : A.Obj}

def FullOn (F : Ordinary.Fun A B) := ∀ x y,
  Function.Injective (F.map (a := x) (b := y)) ∧ Function.Surjective (F.map (a := x) (b := y))

theorem FullOn.iso {F : Ordinary.Fun A B} (h : FullOn F) (a b : A.Obj) :
    Function.Injective (fun p : Iso A a b => p.map F) ∧
    Function.Surjective (fun p : Iso A a b => p.map F) := by
  constructor
  · intro p q e
    exact Frame.iso_ext ((h a b).1 (congrArg Iso.to e))
  intro w
  obtain ⟨f,u⟩ := (h a b).2 w.to
  obtain ⟨g,v⟩ := (h b a).2 w.inv
  have s : A.mul f g = A.one a := (h a a).1 (by rw [F.mul,F.one,u,v,w.unit])
  have t : A.mul g f = A.one b := (h b b).1 (by rw [F.mul,F.one,v,u,w.counit])
  exact ⟨⟨f,g,s,t⟩,Frame.iso_ext u⟩

namespace Bifunctor
variable (H : Bifunctor A B C)

def left (a : A.Obj) : Ordinary.Fun B C where
  obj b := H.obj a b
  map f := H.map (A.one a) f
  one b := H.one a b
  mul f g := by rw [← H.mul,A.left]

def right (b : B.Obj) : Ordinary.Fun A C where
  obj a := H.obj a b
  map f := H.map f (B.one b)
  one a := H.one a b
  mul f g := by rw [← H.mul,B.left]

theorem iso_left {x y : B.Obj} (a : A.Obj) (f : Iso B x y) :
    H.iso (.refl a) f = f.map (H.left a) := rfl
theorem iso_right (p : Iso A a b) (y : B.Obj) :
    H.iso p (.refl y) = p.map (H.right y) := rfl

end Bifunctor

end
end WeakUnits.Tiles
