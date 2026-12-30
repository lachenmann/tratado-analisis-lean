import TratadoAnalisis.Chapter21.Darboux

/-! §21.5. Operaciones y orden. Las sumas se combinan en el refinamiento común. -/

namespace TratadoAnalisis.Chapter21

universe u

open Chapter12 Chapter13 Chapter14 Chapter15 Chapter16 Chapter17 Chapter18

noncomputable section

variable {F : OrderedFieldData.{u}} {A D : Set (El F)} {f g : RFun D}
variable {a b c d x y z l m n r s t u v L M N : El F}

theorem exact_constant (hab : a ≤ b) (sub : closedSegment a b ⊆ D)
    (h : ∀ p : Point D, p.val ∈ closedSegment a b → f p = r) :
    HasIntegral f a b (r * (b-a)) := by
  have k : Controls f a b r r := fun p hp => ⟨le_of_eq (h p hp).symm, le_of_eq (h p hp)⟩
  exact ⟨hab,sub,⟨_,_,k⟩,fun ε => ⟨_,_,.cell hab k,le_rfl,le_rfl,by rw [sub_same]; exact ε.property⟩⟩

theorem integral_constant (hab : a ≤ b) (sub : closedSegment a b ⊆ D) (r : El F) :
    HasIntegral (constFun D r) a b (r * (b-a)) :=
  exact_constant hab sub fun _ _ => rfl

theorem HasIntegral.mono (h : HasIntegral f a b L) (em : ∀ p : Prop, p ∨ ¬p)
    (k : HasIntegral g a b M)
    (le : ∀ p : Point D, p.val ∈ closedSegment a b → f p ≤ g p) : L ≤ M := by
  apply le_by_radii em
  intro ε
  obtain ⟨i,j,p,_,hj,e⟩ := h.approx (halfRadius ε)
  obtain ⟨s,t,q,hs,_,w⟩ := k.approx (halfRadius ε)
  have v := p.compare q h.domain le
  have z := add_lt_add_el e w
  change j-i+(t-s) < half ε.val + half ε.val at z
  rw [twice_half] at z
  have aux := add_le_add_el (le_refl (j-i)) (diff_mono v hs)
  rw [sub_chain] at aux
  exact lt_of_le_of_lt (le_trans (diff_mono hj le_rfl) aux) z

theorem sum_small {ε : Rad F} (h : x < (halfRadius ε).val) (k : y < (halfRadius ε).val) :
    x+y < ε.val := by
  have t : x+y < half ε.val + half ε.val := add_lt_add_el h k
  rwa [twice_half] at t

theorem HasIntegral.add (h : HasIntegral f a b L) (k : HasIntegral g a b M) :
    HasIntegral (addFun f g) a b (L+M) := by
  obtain ⟨m,n,p⟩ := h.bounded
  obtain ⟨s,t,q⟩ := k.bounded
  refine ⟨h.order,h.domain,⟨m+s,n+t,fun x hx => ⟨add_le_add_el (p x hx).1 (q x hx).1,
    add_le_add_el (p x hx).2 (q x hx).2⟩⟩,fun ε => ?_⟩
  obtain ⟨l,u,v,hl,hu,e⟩ := h.approx (halfRadius ε)
  obtain ⟨i,j,w,hi,hj,d⟩ := k.approx (halfRadius ε)
  refine ⟨_,_,v.add w,add_le_add_el hl hi,add_le_add_el hu hj,?_⟩
  rw [add_gap]
  exact sum_small (ε := ε) e d

theorem neg_anti_el (h : x ≤ y) : -y ≤ -x := by
  have t := diff_mono (le_refl (0 : El F)) h
  change 0 + -y ≤ 0 + -x at t
  rwa [zero_plus,zero_plus] at t

theorem neg_sum_el (x y : El F) : -(x+y) = -x + -y := by
  apply Eq.symm
  apply neg_eq
  rw [plus_four,opp_plus,opp_plus,zero_plus]

theorem Bracket.neg (h : Bracket f a b l u) :
    Bracket (fun p => -(f p)) a b (-u) (-l) := by
  induction h with
  | cell hab p =>
    rw [← neg_times,← neg_times]
    exact .cell hab fun x hx => ⟨neg_anti_el (p x hx).2,neg_anti_el (p x hx).1⟩
  | join _ _ ih ik =>
    rw [neg_sum_el, neg_sum_el]
    exact ih.join ik

theorem HasIntegral.neg (h : HasIntegral f a b L) :
    HasIntegral (fun p => -(f p)) a b (-L) := by
  obtain ⟨m,n,p⟩ := h.bounded
  refine ⟨h.order,h.domain,⟨-n,-m,fun x hx =>
    ⟨neg_anti_el (p x hx).2,neg_anti_el (p x hx).1⟩⟩,fun ε => ?_⟩
  obtain ⟨i,j,w,hi,hj,e⟩ := h.approx ε
  refine ⟨_,_,w.neg,neg_anti_el hj,neg_anti_el hi,?_⟩
  change -i + - -j < ε.val
  rw [neg_neg_el,plus_comm]
  exact e

theorem HasIntegral.sub (h : HasIntegral f a b L) (k : HasIntegral g a b M) :
    HasIntegral (subFun f g) a b (L-M) := h.add k.neg

theorem Bracket.scale_nn (h : Bracket f a b l u) (hr : 0 ≤ r) :
    Bracket (scaleFun r f) a b (r*l) (r*u) := by
  induction h with
  | cell hab p =>
    rw [← times_assoc, ← times_assoc]
    exact .cell hab fun x hx => ⟨mul_left (p x hx).1 hr, mul_left (p x hx).2 hr⟩
  | join _ _ ih ik =>
    rw [times_plus,times_plus]
    exact ih.join ik

theorem HasIntegral.scale_nn (h : HasIntegral f a b L) (hr : 0 ≤ r) :
    HasIntegral (scaleFun r f) a b (r*L) := by
  obtain ⟨m,n,p⟩ := h.bounded
  refine ⟨h.order,h.domain,⟨r*m,r*n,fun x hx =>
    ⟨mul_left (p x hx).1 hr,mul_left (p x hx).2 hr⟩⟩,fun ε => ?_⟩
  obtain ⟨i,j,w,hi,hj,e⟩ := h.approx (dividedRadius ε (enlarged hr))
  refine ⟨_,_,w.scale_nn hr,mul_left hi hr,mul_left hj hr,?_⟩
  rw [← times_minus]
  exact scaled_error (K := enlarged hr) (ε := ε) (lt_plus r (pos_one F)).le e
    ((sub_nonneg_iff _ _).mpr (le_trans hi hj))

theorem HasIntegral.scale (h : HasIntegral f a b L) (r : El F) :
    HasIntegral (scaleFun r f) a b (r*L) := by
  rcases comparable 0 r with k | k
  · exact h.scale_nn k
  have nn : 0 ≤ -r := by
    have y := (sub_nonneg_iff _ _).mpr k
    change 0 ≤ 0 + -r at y
    rwa [zero_plus] at y
  have q := (h.scale_nn nn).neg
  have eq : (fun p => -(scaleFun (-r) f p)) = scaleFun r f := by
    funext p
    rw [scaleFun,neg_times,neg_neg_el]
    rfl
  rw [eq,neg_times,neg_neg_el] at q
  exact q

theorem HasIntegral.linear (h : HasIntegral f a b L) (k : HasIntegral g a b M) (r s : El F) :
    HasIntegral (addFun (scaleFun r f) (scaleFun s g)) a b (r*L+s*M) :=
  (h.scale r).add (k.scale s)

theorem HasIntegral.nonneg (h : HasIntegral f a b L) (em : ∀ p : Prop, p ∨ ¬p)
    (h0 : ∀ x : Point D, x.val ∈ closedSegment a b → 0 ≤ f x) : 0 ≤ L := by
  have t := (integral_constant h.order h.domain 0).mono em h h0
  rwa [zero_times] at t

end

end TratadoAnalisis.Chapter21
