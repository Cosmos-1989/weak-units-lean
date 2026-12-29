module
public import WeakUnits.FibrewiseAdjustment

@[expose] public section

/-! # Sections of the glued family and the relative correction criterion -/
namespace WeakUnits.Pasting.Horn.Classifier
open Theta (times)
open Cylinder (const)
noncomputable section
variable {V W : Type} {X Y Z B C T : Simp} {n m k : Nat}
variable {D : Sub B} {u : Map D.toSimp C} {p : Map X C} {q : Map Y B}
open PathObject MappingPath
open Fillers (inc)
variable {U R : Sub T}
namespace Linking
variable (g : Linking D u p q)

/-- Strict extension on the source side with equality on the target
side relaxed to a fibrewise path relative to the given subobject. -/
def Corrects : Prop :=
  ∀ {T : Simp} {U R : Sub T} (j : Below U R)
    (a : PartialMap U (Fork.obj u p)) (d : PartialMap R D.toSimp) (y : PartialMap R Y),
    a.post (Fork.first u p) = d.restr j → d.post D.incl = y.post q →
    a.post g.send = y.restr j →
    ∃ x : PartialMap R (Fork.obj u p), x.restr j = a ∧ x.post (Fork.first u p) = d ∧
      ∃ w : PartialMap R (path Y), w.post (ev Y 0) = x.post g.send ∧ w.post (ev Y 1) = y ∧
        w.post (paths q) = (y.post q).post (steady B) ∧ w.restr j = (y.restr j).post (steady Y)

def region (D : Sub B) (b : PartialMap (full T) B) : Sub T where
  has t := D.has (b.val t trivial)
  stable f _ h := (b.natural f _ trivial).symm ▸ D.stable f h

def overlap (U R : Sub T) : Sub T where
  has t := U.has t ∧ R.has t
  stable f _ h := ⟨U.stable f h.1,R.stable f h.2⟩

def inside (D : Sub B) (b : PartialMap (full T) B) :
    PartialMap (region D b) D.toSimp :=
  ⟨fun t h => ⟨b.val t trivial,h⟩,fun f _ _ => Subtype.ext (b.natural f _ _)⟩

variable {b : PartialMap (full T) B} {a : PartialMap U g.space}

def slice (e : a.post g.projection = b.restr (inc U)) :
    PartialMap (overlap U (region D b)) (Fork.obj u p) :=
  (Fork.make ((inside D b).restr (show Below (overlap U (region D b)) (region D b)
      from fun _ h => h.2)) (a.restr (fun _ h => h.1)) (f := D.incl) (g := g.projection)
      (PartialMap.ext fun x h => (val_eq e x h.1).symm)).post
    (Fork.pair (Fork.first _ _) g.retrieve g.original.under)

theorem slice_send (e : a.post g.projection = b.restr (inc U)) {t : T.obj n}
    (h : U.has t) (k : (region D b).has t) :
    g.send.app ((g.slice e).val t ⟨h,k⟩) = (a.val t h).outer :=
  congrArg Piece.outer (g.original.forth ⟨(inside D b).val t k,a.val t h,(val_eq e t h).symm⟩)

end Linking
end
end WeakUnits.Pasting.Horn.Classifier
