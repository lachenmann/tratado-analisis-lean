import TratadoAnalisis.Chapter21.Tagged

/-! §§21.2.5 y 21.5.3–5. Identidad de la brecha y estimaciones en una misma partición. -/

namespace TratadoAnalisis.Chapter21

universe u

open Chapter12 Chapter13 Chapter14 Chapter15 Chapter16 Chapter17 Chapter18

noncomputable section

variable {F : OrderedFieldData.{u}} {A D : Set (El F)} {f g : RFun D}
variable {a b c d x y z l m n r s t u v L M N : El F}

variable {p : Partition a b}

inductive OscillationSum (f : RFun D) : {a b : El F} → Partition a b → El F → Prop
  | leaf {a b m M : El F} (h : a < b) (k : LocalExtrema f a b m M) :
      OscillationSum f (.leaf h) ((M-m)*(b-a))
  | join {a c b s t : El F} {p : Partition a c} {q : Partition c b}
      (h : OscillationSum f p s) (k : OscillationSum f q t) :
      OscillationSum f (p.join q) (s+t)

theorem Darboux.oscillation_sum (h : Darboux f p l u) : OscillationSum f p (u-l) := by
  induction h with
  | @leaf a b m M h k =>
    have z := OscillationSum.leaf h k
    rw [times_comm (M-m),times_minus,times_comm _ M,times_comm _ m] at z
    exact z
  | join _ _ ih ik =>
    rw [add_gap]
    exact ih.join ik

theorem LocalExtrema.add (h : LocalExtrema f a b l u) (k : LocalExtrema g a b s t)
    (z : LocalExtrema (addFun f g) a b m M) : l+s ≤ m ∧ M ≤ u+t :=
  ⟨z.inf _ fun x hx => add_le_add_el (h.bounds x hx).1 (k.bounds x hx).1,
   z.sup _ fun x hx => add_le_add_el (h.bounds x hx).2 (k.bounds x hx).2⟩

theorem Darboux.add (h : Darboux f p l u) (k : Darboux g p s t)
    (z : Darboux (addFun f g) p m M) : l+s ≤ m ∧ M ≤ u+t := by
  induction h generalizing s t m M with
  | leaf h v =>
    cases k with
    | leaf _ w =>
      cases z with
      | leaf _ q =>
        rw [← plus_times,← plus_times]
        have nn := (sub_nonneg_iff _ _).mpr h.le
        exact ⟨mul_le_el (v.add w q).1 nn,mul_le_el (v.add w q).2 nn⟩
  | join _ _ ih ik =>
    cases k with
    | join p q =>
      cases z with
      | join v w =>
        obtain ⟨x,y⟩ := ih p v
        obtain ⟨x',y'⟩ := ik q w
        have a := add_le_add_el x x'
        have b := add_le_add_el y y'
        rw [plus_four] at a b
        exact ⟨a,b⟩

theorem LocalExtrema.neg (h : LocalExtrema f a b m M) :
    LocalExtrema (fun x => -(f x)) a b (-M) (-m) := by
  refine ⟨fun x hx => ⟨neg_anti_el (h.bounds x hx).2,neg_anti_el (h.bounds x hx).1⟩,?_,?_⟩
  · intro r hr
    have t := neg_anti_el (h.sup (-r) (fun x hx => by
      have w := neg_anti_el (hr x hx)
      rwa [neg_neg_el] at w))
    rwa [neg_neg_el] at t
  · intro r hr
    have t := neg_anti_el (h.inf (-r) (fun x hx => by
      have w := neg_anti_el (hr x hx)
      rwa [neg_neg_el] at w))
    rwa [neg_neg_el] at t

theorem LocalExtrema.scale_pos (h : LocalExtrema f a b m M) (hr : 0 < r) :
    LocalExtrema (scaleFun r f) a b (r*m) (r*M) := by
  refine ⟨fun x hx => ⟨mul_left (h.bounds x hx).1 hr.le,mul_left (h.bounds x hx).2 hr.le⟩,?_,?_⟩
  · intro w hw
    have t := h.inf (w*recip r (ne_of_gt hr)) (fun x hx => by
      apply (Chapter12.scale _ _ hr).mp
      rw [div_cancel,times_comm]
      exact hw x hx)
    have v := mul_le_el t hr.le
    rwa [div_cancel,times_comm] at v
  · intro w hw
    have t := h.sup (w*recip r (ne_of_gt hr)) (fun x hx => by
      apply (Chapter12.scale _ _ hr).mp
      rw [div_cancel,times_comm]
      exact hw x hx)
    have v := mul_le_el t hr.le
    rwa [div_cancel,times_comm] at v

theorem Darboux.scale_pos (h : Darboux f p l u) (hr : 0 < r) :
    Darboux (scaleFun r f) p (r*l) (r*u) := by
  induction h with
  | leaf hab k =>
    rw [← times_assoc,← times_assoc]
    exact .leaf hab (k.scale_pos hr)
  | join _ _ ih ik =>
    rw [times_plus,times_plus]
    exact ih.join ik

theorem Darboux.neg (h : Darboux f p l u) :
    Darboux (fun x => -(f x)) p (-u) (-l) := by
  induction h with
  | leaf hab k =>
    rw [← neg_times,← neg_times]
    exact .leaf hab k.neg
  | join _ _ ih ik =>
    rw [neg_sum_el,neg_sum_el]
    exact ih.join ik

theorem Darboux.scale_neg (h : Darboux f p l u) (hr : r < 0) :
    Darboux (scaleFun r f) p (r*u) (r*l) := by
  have nn : 0 < -r := by
    have t := (sub_pos_iff _ _).mpr hr
    change 0 < 0 + -r at t
    rwa [zero_plus] at t
  have k := (h.scale_pos nn).neg
  have e : (fun p => -(scaleFun (-r) f p)) = scaleFun r f := by
    funext x
    rw [scaleFun,neg_times,neg_neg_el]
    rfl
  rwa [e,neg_times,neg_times,neg_neg_el,neg_neg_el] at k

theorem darboux_constant (r : El F) (p : Partition a b) (sub : closedSegment a b ⊆ D) :
    Darboux (constFun D r) p (r*(b-a)) (r*(b-a)) := by
  induction p with
  | @leaf a b h =>
    have ha : a ∈ closedSegment a b := ⟨le_rfl,h.le⟩
    exact .leaf h ⟨fun _ _ => ⟨le_rfl,le_rfl⟩,
      fun _ k => k ⟨a,sub ha⟩ ha,fun _ k => k ⟨a,sub ha⟩ ha⟩
  | join p q ih ik =>
    have t := (ih (Set.Subset.trans (seg_sub le_rfl q.lt.le) sub)).join
      (ik (Set.Subset.trans (seg_sub p.lt.le le_rfl) sub))
    rwa [sum_width] at t

end

end TratadoAnalisis.Chapter21
