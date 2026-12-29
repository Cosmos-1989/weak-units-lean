module
public import WeakUnits.TransportedArrowGrid

@[expose] public section

/-! # Relative uniqueness of extensions of prescribed tracks -/
namespace WeakUnits.Rezk.Kan.MG
open Tamsamani Transfer
open Ordinary (Relative RelFun)
noncomputable section
variable {C D E : Relative.{1,0}} {X Y Z : Space.{1} 1}
namespace Vertices

theorem relative {i : Hom X Y} (h : Anodyne i) (d : Fibrant Z)
    {f g : Hom Y Z} (e : i.comp f = i.comp g) :
    ∃ v : Hom (cylinder Y) Z, evaluate v 0 = f ∧ evaluate v 1 = g ∧
      (cyl i).comp v = (forget X).comp (i.comp f) := by
  have b : ∀ {p k} (x : (boundary 1).obj.pt p k) (t : X.pt p k),
      ((forget X).comp (i.comp f)).app (x.val,t) = (endpoint f g).app (x,i.app t) := by
    intro p k x t
    change f.app (i.app t) = (chooseEnd f g (x.val.app 0)).app (i.app t)
    unfold chooseEnd
    split
    · rfl
    exact app_eq e t
  obtain ⟨v,r,s⟩ := h.relative d (boundary 1) ((forget X).comp (i.comp f)) (endpoint f g) b
  exact ⟨v,Hom.ext (fun t => s ⟨atTime 0 _,fun _ => rfl⟩ t),
    Hom.ext (fun t => s ⟨atTime 1 _,fun _ => rfl⟩ t),Hom.ext (fun t => r t.1 t.2)⟩

theorem tracks_unique (d : Fibrant Z) (i : Hom X Y)
    {f g : Hom (cylinder Y) Z} (u : evaluate f 0 = evaluate g 0)
    (e : (cyl i).comp f = (cyl i).comp g) :
    ∃ v : Hom (cylinder Y) Z, evaluate v 0 = evaluate f 1 ∧ evaluate v 1 = evaluate g 1 ∧
      (cyl i).comp v = (forget X).comp (i.comp (evaluate f 1)) := by
  let S := tube (range i) 0
  have a : Anodyne (incl S) := fun h => FibreMap.large h _ _
  have p : (incl S).comp f = (incl S).comp g := by
    apply Hom.ext
    rintro p k ⟨⟨t,x⟩,l⟩
    change (∃ z, i.app z = x) ∨ t = atTime 0 k at l
    rcases l with ⟨z,rfl⟩|rfl
    · exact app_eq e (t,z)
    exact app_eq u x
  obtain ⟨v,s,t,r⟩ := relative a d p
  exact ⟨(cyl (atEnd 1 Y)).comp v,Hom.ext (fun x => app_eq s (atTime 1 _,x)),
    Hom.ext (fun x => app_eq t (atTime 1 _,x)),Hom.ext (fun x =>
      app_eq r (x.1,⟨(atTime 1 _,i.app x.2),.inl ⟨_,rfl⟩⟩))⟩

end Vertices
end
end WeakUnits.Rezk.Kan.MG
