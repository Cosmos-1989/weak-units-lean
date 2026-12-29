module
public import WeakUnits.TrackComparison

@[expose] public section

/-! # All prescribed tuple fibres of a transported localization equivalence -/
namespace WeakUnits.Rezk.Kan.MG
open Tamsamani Transfer
open Ordinary (Relative RelFun)
noncomputable section
variable {C D E : Relative.{1,0}} {X Y Z : Space.{1} 1}
namespace Vertices
namespace Transport
variable {F : RelFun C D} {h : Ids C} {k : Ids D} {l : WeakLaws D}
  {s : C.Obj → D.Obj} {w : ∀ a, D.Hom (F.obj a) (s a)} {e : ∀ a, D.weak (w a)}
  (T T' : Transport F h k l s w e)
variable {m : Nat}

abbrev vertices (h : Ids C) (x : Fin (m+1) → C.Obj) : Tuple (CSS.presentation C) m :=
  fun i => objectOf h (x i)

def strings (x : Fin (m+1) → C.Obj) :
    Hom (fibre (CSS.presentation C) (vertices h x))
      (fibre (CSS.presentation D) (vertices k (s ∘ x))) where
  app := fun {p r} t => ⟨T.sent.app t.val,by
    intro i
    rw [← T.sent.nat,t.property i,T.sent.nat]
    exact congrArg ((CSS.presentation D).res _ _) (T.on_objects (x i))⟩
  nat _ _ _ := Subtype.ext (T.sent.nat _ _ _)

private theorem fixed {f : Hom X Y} (d : DK f) (a : Tuple X m) (b : Tuple Y m)
    (r : ∀ i, f.app (a i) = b i) (u : Hom (fibre X a) (fibre Y b))
    (t : ∀ {p k} (z : (fibre X a).pt p k), (u.app z).val = f.app z.val) :
    Invertible u := by
  have e : (fun i => f.app (a i)) = b := funext r
  subst b
  have l : u = fibreNat f a := Hom.ext (fun z => Subtype.ext (t z))
  rw [l]
  exact d.strings a

theorem tuple_test (c : Equivalence F) (x : Fin (m+1) → C.Obj) :
    Invertible (T.strings x) :=
  fixed (T.dk c) _ _ (fun i => T.on_objects (x i)) _ (fun _ => rfl)

theorem common :
    ∃ p : Hom (cylinder (CSS.presentation C)) (CSS.presentation D),
      evaluate p 0 = T.sent ∧ evaluate p 1 = T'.sent ∧
      (cyl (includeObj h)).comp p = (forget _).comp (selected k s) := by
  obtain ⟨p,a,b,d⟩ := tracks_unique (CSS.isComplete D).fibrant (includeObj h)
    (T.initial.trans T'.initial.symm) (T.tracks.trans T'.tracks.symm)
  exact ⟨p,a,b,d.trans (congrArg (Hom.comp (forget _)) T.on_vertices)⟩

end Transport
end Vertices
end
end WeakUnits.Rezk.Kan.MG
