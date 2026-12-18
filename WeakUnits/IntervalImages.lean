module
public import WeakUnits.ConnectedCores

@[expose] public section

/-! # An inert cell contained in the image of a theta operation -/
namespace WeakUnits.Theta
open Site
namespace Expansion
variable {C : Cat} {S : Support C} {x y z t g u : C.Obj}

def Inside (S : Support C) (f : C.hom x y) (j : C.hom g y) :=
  ∃ a : C.hom g (S.image f), C.mul a (S.embed f) = j

theorem image_iff {a : C.hom x z} {b : C.hom z y} (p : S.active a) (q : S.inert b)
    (j : C.hom g y) : Inside S (C.mul a b) j ↔ ∃ d, C.mul d b = j := by
  obtain ⟨h,k,e⟩ := S.spec (C.mul a b)
  obtain ⟨l,_,_,u,_⟩ := S.least h k q e
  obtain ⟨r,_,_,v,_⟩ := S.least p q k e.symm
  exact ⟨fun ⟨d,w⟩ => ⟨C.mul d l,by rw [C.assoc,u,w]⟩,
    fun ⟨d,w⟩ => ⟨C.mul d r,by rw [C.assoc,v,w]⟩⟩

theorem active {f : C.hom x y} (p : S.active f) (j : C.hom g y) : Inside S f j := by
  have h := (image_iff p (S.inert_id _) j).mpr ⟨_,C.right _⟩
  rw [C.right] at h
  exact h

theorem Inside.pre {f : C.hom x y} {j : C.hom g y}
    (h : Inside S f j) (i : C.hom u g) : Inside S f (C.mul i j) := by
  obtain ⟨d,rfl⟩ := h
  exact ⟨C.mul i d,C.assoc _ _ _⟩

theorem Inside.after {f : C.hom x y} {j : C.hom g y} {i : C.hom z x}
    (h : Inside S (C.mul i f) j) : Inside S f j := by
  obtain ⟨a,rfl⟩ := h
  obtain ⟨d,_,e⟩ := S.pre i f
  exact ⟨C.mul a d,by rw [C.assoc,e]⟩

structure Occurs (S : Support C) (f : C.hom x y) (j : C.hom g y) where
  shape : C.Obj
  cell : C.hom shape x
  small : S.globe shape
  inert : S.inert cell
  covers : Inside S (C.mul cell f) j

def Occurs.Sub {f : C.hom x y} {j : C.hom g y} (a b : Occurs S f j) :=
  ∃ r, C.mul r b.cell = a.cell

def Connected (S : Support C) (f : C.hom x y) (j : C.hom g y) :=
  ∀ {D : Type} (p : Occurs S f j → D), (∀ a b, a.Sub b → p a = p b) → ∃ d, ∀ a, p a = d
end Expansion
end WeakUnits.Theta
