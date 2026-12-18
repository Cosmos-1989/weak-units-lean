module
public import WeakUnits.QualifiedFibres

@[expose] public section

/-! # Cancelling a restriction over a specified set of vertices -/
namespace WeakUnits.Pasting
open Theta (times)
open Cylinder (const)
variable {K L X Y Z : Simp} {U V W : Sub K} {n m k : Nat}

variable {A B C D : Simp}
open Theta.Site (simplexMap)

namespace Lifting
open Track
variable {p : Map X Y} {q : Map Y Z} {i : Below U V}

variable {P : Z.obj 0 → Prop}

theorem track (h : Qualified q P) (i : Below U V) (a b : PartialMap V Y)
    (e : a.restr i = b.restr i) (v : a.post q = b.post q) (g : Good P (b.post q)) :
    ∃ d : PartialMap (line V) Y, d.restr (mono i) = cylinder (b.restr i) ∧
      along d 0 = a ∧ along d 1 = b := by
  let u := cylinder (b.restr i)
  have w : u.EqualOn (faces a b) := along_faces i u a b e.symm rfl
  have eq : (u.glue _ w).post q = (cylinder (b.post q)).restr (frame i) := by
    apply PartialMap.ext
    rintro n ⟨x,t⟩ (l|l|l)
    · exact congrArg q.app (u.first _ w _ l)
    · exact (congrArg q.app ((u.second _ w _ (.inl l)).trans
        ((edge a 0).first _ (face_agree a b) _ l))).trans (val_eq v x l.1)
    exact congrArg q.app ((u.second _ w _ (.inr l)).trans
        ((edge a 0).second _ (face_agree a b) _ l))
  obtain ⟨s,t,_⟩ := h (frame i) (cylinder (b.post q)) (fun x w => g x.1 w) _ eq
  refine ⟨s,PartialMap.ext fun x r => (val_eq t x (.inl r)).trans (u.first _ w x r),?_,?_⟩
  · apply PartialMap.ext
    intro n x r
    have z : (endAt V 0).has (m := n) (x,const 0 n) := ⟨r,rfl⟩
    exact (val_eq t _ (.inr (.inl z))).trans ((u.second _ w _ (.inl z)).trans (at_face a b x r))
  apply PartialMap.ext
  intro n x r
  have z : (endAt V 1).has (m := n) (x,const 1 n) := ⟨r,rfl⟩
  exact (val_eq t _ (.inr (.inr z))).trans ((u.second _ w _ (.inr z)).trans (at_far a b x r))

theorem Qualified.cancel (k : KanFibration p) (h : Qualified q P)
    (c : Qualified (p.thenMap q) P) : Qualified p (fun y => P (q.app y)) := by
  intro K U V i b g a e
  obtain ⟨r,l,u⟩ := c i (b.post q) g a (congrArg (fun t => PartialMap.post t q) e)
  obtain ⟨d,w,x,y⟩ := track h i (r.post p) b ((congrArg (fun t => PartialMap.post t p) l).trans e) u g
  obtain ⟨t,v,_,m⟩ := Track.lift k i 0 (cylinder a) r d l.symm
    ((congrArg cylinder e).trans w.symm) x.symm
  exact ⟨along t 1,congrArg (fun s => along s 1) v,(congrArg (fun s => along s 1) m).trans y⟩

end Lifting
end WeakUnits.Pasting
