module
public import WeakUnits.ColumnFunctor

@[expose] public section

/-! # Named hom diagrams of a binary product -/
namespace WeakUnits.Theta.Positive
open Site Strings Collapse.Wreath
open Disks (globes)
open Realization (realize insert send Pointwise)
open Outer (CompleteSegal ob)
open Outer.Action (atPair hom)
open Outer.DK (sends onHomAt)
open Pasting (HEquiv)
open Assembly (pairMarks)
noncomputable section
namespace NamedColumn
variable {n : Nat} {P Q R : Space (site (n+1))} {X Y Z : Space (site n)}
  {M : Marking (globes (n+1)) P} {N : Marking (globes (n+1)) Q} {H : Marking (globes (n+1)) R}
  {A : Marking (globes n) X} {B : Marking (globes n) Y} {D : Marking (globes n) Z}
  {a b : (P.obj (theta (n+1)).pt).obj 0} {c d : (Q.obj (theta (n+1)).pt).obj 0}

open Selector (Compatible first second)

variable (U : Column M a b A) (W : Column N c d B)

def pair : Column (pairMarks M N) (a,c) (b,d) (pairMarks A B) where
  edge t :=
    ⟨fun v => ((U.edge t).app v.1,(W.edge t).app v.2),
      fun p v => Prod.ext ((U.edge t).natural p v.1) ((W.edge t).natural p v.2)⟩
  src t _ v := Prod.ext (U.src t v.1) (W.src t v.2)
  tgt t _ v := Prod.ext (U.tgt t v.1) (W.tgt t v.2)
  natural g p _ v := Prod.ext (U.natural g p v.1) (W.natural g p v.2)
  marks i v h := ⟨U.marks i v.1 h.1,W.marks i v.2 h.2⟩

def productMap (M : Marking (globes (n+1)) P) (N : Marking (globes (n+1)) Q) :=
  (send (first M N)).pair (send (second M N))

theorem product_vertex (a : V P) (c : V Q) :
    sends (C := theta n) (productMap M N) (vertex (pairMarks M N) (a,c)) =
      (vertex M a,vertex N c) :=
  Prod.ext (@map_vertex n (P.prod Q) P (pairMarks M N) M (a,c) a (first M N) rfl)
    (@map_vertex n (P.prod Q) Q (pairMarks M N) N (a,c) c (second M N) rfl)

def split (M : Marking (globes (n+1)) P) (N : Marking (globes (n+1)) Q)
    (a b : V P) (c d : V Q) (t : (theta n).Obj) :
    Pasting.SimpIso
      ((hom (C := theta n) ((realize M).prod (realize N)) (vertex M a,vertex N c)
        (vertex M b,vertex N d)).obj t)
      (times ((room M a b).obj t) ((room N c d).obj t)) where
  to :=
    { app v := (⟨v.val.1,congrArg Prod.fst v.property.1,congrArg Prod.fst v.property.2⟩,
        ⟨v.val.2,congrArg Prod.snd v.property.1,congrArg Prod.snd v.property.2⟩)
      natural _ _ := rfl }
  inv :=
    { app v := ⟨(v.1.val,v.2.val),Prod.ext v.1.property.1 v.2.property.1,
        Prod.ext v.1.property.2 v.2.property.2⟩
      natural _ _ := rfl }
  left _ := rfl
  right _ := rfl

def project (M : Marking (globes (n+1)) P) (N : Marking (globes (n+1)) Q)
    (a b : V P) (c d : V Q) : Transform (room (pairMarks M N) (a,c) (b,d))
      ((room M a b).prod (room N c d)) :=
  (induced (first M N) rfl rfl).pair (induced (second M N) rfl rfl)

theorem project_equiv (h : Compatible M N) (a b : V P) (c d : V Q) :
    Pointwise (project M N a b c d) := by
  have g : Pointwise (productMap M N) := h.pair
  have k := ((Outer.DK.criterion (productMap M N) (Realization.complete _)
    (Assembly.binary_complete (Realization.complete _) (Realization.complete _))).mp g).2
    (vertex (pairMarks M N) (a,c)) (vertex (pairMarks M N) (b,d))
  have w := (Outer.DK.specified (productMap M N) (product_vertex a c) (product_vertex b d)).mp k
  exact fun t => (w t).comp (.of_iso (split M N a b c d t))

end NamedColumn
end
end WeakUnits.Theta.Positive
