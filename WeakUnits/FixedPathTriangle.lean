module
public import WeakUnits.SingleHomotopy
public import WeakUnits.DoubledVertex

@[expose] public section

/-! # Deforming the long edge of a horizontal triangle along a vertical path -/

namespace WeakUnits.Rezk.Kan.MG.RelativePath
open Tamsamani Transfer
noncomputable section
open Classical
open CSS (row)
open Rows (skip)
open Pin (Miss)
variable {m n k l : Nat} {X : Space.{1} 1} {a : Tuple X 1}

def rim : Part (row 2) where
  has t := ∃ j : Fin 3, Miss t j.val
  stable d _ _ h := by
    obtain ⟨j,u⟩ := h
    exact ⟨j,fun i => u (d.1.app i)⟩

def collapse : Delta 2 1 := Repeat.dup 1

def time (d : Delta m 2) (t : Delta k 1) : Delta k 1 :=
  if Miss d 1 then t else atTime 0 k

theorem stationary (v : (fibre X a).pt () 1) (d : Delta m 1)
    (e : ∀ i, d.app i = d.app 0) (s t : Delta k 1) :
    X.res (op d) s v.val = X.res (op d) t v.val := by
  let i := d.app 0
  have b : d = (Delta.drop m).comp (Delta.point i) := Delta.ext fun j => e j
  have h : X.res (op (Delta.point i)) s v.val = X.res (op (Delta.point i)) t v.val :=
    (v.property.restrict i () s).trans (v.property.restrict i () t).symm
  have u := congrArg (X.res (op (Delta.drop m)) (Delta.ident k)) h
  rw [X.comp,X.comp] at u
  rw [b]
  exact u

theorem flatten {d : Delta m 2} {b : Delta n m} (h : ∃ j : Fin 3, Miss d j.val)
    (l : ¬ Miss d 1) (r : Miss (b.comp d) 1) (i : Fin (n+1)) :
    ((b.comp d).comp collapse).app i = ((b.comp d).comp collapse).app 0 := by
  obtain ⟨j,h⟩ := h
  have ne : j.val ≠ 1 := fun t => l (t ▸ h)
  have t : (b.comp d).app i = (b.comp d).app 0 := by
    apply Fin.ext
    have u : ((b.comp d).app i).val ≠ j.val := h (b.app i)
    have w : ((b.comp d).app 0).val ≠ j.val := h (b.app 0)
    have p := r i
    have q := r 0
    omega
  exact congrArg collapse.app t

def deform (v : (fibre X a).pt () 1) : Hom (tube rim 0).obj X where
  app t := X.res (op (t.val.2.comp collapse)) (time t.val.2 t.val.1) v.val
  nat := by
    rintro ⟨m,⟨⟩⟩ ⟨n,⟨⟩⟩ k l b s t
    let d : Delta n 2 := t.val.2
    change X.res (op ((b.1.comp d).comp collapse)) (time (b.1.comp d) (s.comp t.val.1)) v.val =
      X.res b s (X.res (op (d.comp collapse)) (time d t.val.1) v.val)
    refine Eq.trans ?_ (X.comp b (op (d.comp collapse)) s (time d t.val.1) v.val).symm
    change _ = X.res (op ((b.1.comp d).comp collapse)) (s.comp (time d t.val.1)) v.val
    unfold time
    by_cases u : Miss d 1
    · rw [ite_eq_left u,ite_eq_left (show Miss (b.1.comp d) 1 from fun i => u (b.1.app i))]
    rw [ite_eq_right u]
    by_cases h : Miss (b.1.comp d) 1
    · rw [ite_eq_left h]
      rcases t.property with r|r
      · exact stationary v _ (flatten r u h) _ _
      rw [r]
    rw [ite_eq_right h]
    rfl


theorem cap (d : Fibrant X) (v : (fibre X a).pt () 1) :
    ∃ z : X.pt (key 2) 0, ∀ j : Fin 3,
      X.res (op (skip j)) (Delta.ident 0) z =
        X.res (op ((skip j).comp collapse)) (time (skip j) (atTime 1 0)) v.val := by
  obtain ⟨w,e⟩ := d.tube rim 0 (deform v)
  refine ⟨w.app (p := key 2) (k := 0) (atTime 1 0,Delta.ident 2),?_⟩
  intro j
  refine Eq.trans (w.nat (op (skip j)) (Delta.ident 0) (atTime 1 0,Delta.ident 2)).symm ?_
  exact app_eq e (p := key 1) (k := 0)
    ⟨(atTime 1 0,skip j),.inl ⟨j,Inner.skip_ne j⟩⟩

end
end WeakUnits.Rezk.Kan.MG.RelativePath
