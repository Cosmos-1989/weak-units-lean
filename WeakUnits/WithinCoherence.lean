module
public import WeakUnits.AcrossCoherence

@[expose] public section

/-! # Lifting the multiplication laws and interchange through hom objects -/
namespace WeakUnits.StrictTower.Globes
open Theta Theta.Site
noncomputable section
variable {V : Cartesian} {F : Family V} {n k i j : Nat}

variable {p : Pairing F} {P Q : Law F}

theorem Coherent.inside (H : Coherent p P) : Coherent p.inside (Within F P) where
  unique := by
    rintro A _ _ _ _ ⟨i,j,s,t,u,rfl,rfl,rfl,r⟩ ⟨k,l,f,g,h,e,d,rfl,q⟩
    obtain ⟨rfl,rfl,e⟩ := Slot.mk.inj e
    cases eq_of_heq e
    cases eq_of_heq (Slot.mk.inj d).2.2
    exact congrArg (Slot.mk _ _) (H.unique r q)
  assoc := by
    rintro A _ _ _ _ _ ⟨i,j,s,t,u,rfl,rfl,rfl,r⟩ ⟨k,l,f,g,h,e,rfl,rfl,q⟩
    obtain ⟨rfl,rfl,e⟩ := Slot.mk.inj e
    cases eq_of_heq e
    obtain ⟨w,y,z⟩ := H.assoc r q
    exact ⟨_,⟨i,j,u,g,w,rfl,rfl,rfl,y⟩,i,j,s,h,w,rfl,rfl,rfl,z⟩
  natural := by
    rintro A B _ _ _ G ⟨i,j,s,t,u,rfl,rfl,rfl,r⟩
    change Functor A B at G
    exact ⟨G.obj i,G.obj j,_,_,_,rfl,rfl,rfl,H.natural (G.hom i j) r⟩
  joint := by
    rintro A B _ _ _ _ _ _ ⟨i,j,s,t,u,rfl,rfl,rfl,r⟩ ⟨k,l,f,g,h,rfl,rfl,rfl,q⟩
    exact ⟨(i,k),(j,l),_,_,_,rfl,rfl,rfl,H.joint r q⟩

/-- The horizontal composition map is itself a functor. -/
theorem Coherent.cross (H : Coherent p Q) : Exchange (F := Globes.inside F) (Across p) (Within F Q) := by
  rintro A _ _ _ _ _ _ _ _ ⟨i,j,s,t,u,rfl,rfl,rfl,r⟩ ⟨k,l,f,g,h,rfl,rfl,rfl,q⟩
    ⟨a,b,c,v,w,e,d,rfl⟩ ⟨a',b',c',v',w',e',d',rfl⟩
  obtain ⟨rfl,rfl,e⟩ := Slot.mk.inj e
  obtain ⟨rfl,rfl,d⟩ := Slot.mk.inj d
  obtain ⟨rfl,rfl,e'⟩ := Slot.mk.inj e'
  obtain ⟨_,rfl,d'⟩ := Slot.mk.inj d'
  cases eq_of_heq e
  cases eq_of_heq d
  cases eq_of_heq e'
  cases eq_of_heq d'
  exact ⟨_,⟨_,_,_,u,h,rfl,rfl,rfl⟩,_,_,_,_,_,rfl,rfl,rfl,
    H.natural (Enriched.toGraph A |>.compose _ _ _) (H.joint r q)⟩

theorem Exchange.inside (H : Exchange P Q) : Exchange (F := Globes.inside F) (Within F P) (Within F Q) := by
  rintro A _ _ _ _ _ _ _ _ ⟨i,j,s,t,u,rfl,rfl,rfl,r⟩ ⟨k,l,f,g,h,rfl,rfl,rfl,q⟩
    ⟨a,b,v,w,z,e,d,rfl,p₁⟩ ⟨a',b',v',w',z',e',d',rfl,p₂⟩
  obtain ⟨rfl,rfl,e⟩ := Slot.mk.inj e
  obtain ⟨rfl,rfl,d⟩ := Slot.mk.inj d
  obtain ⟨rfl,rfl,e'⟩ := Slot.mk.inj e'
  cases eq_of_heq e
  cases eq_of_heq d
  cases eq_of_heq e'
  cases eq_of_heq (Slot.mk.inj d').2.2
  obtain ⟨v,g₁,g₂⟩ := H r q p₁ p₂
  exact ⟨_,⟨_,_,_,_,v,rfl,rfl,rfl,g₁⟩,_,_,_,_,_,rfl,rfl,rfl,g₂⟩

end
end WeakUnits.StrictTower.Globes
