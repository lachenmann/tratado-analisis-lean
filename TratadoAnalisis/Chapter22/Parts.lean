import TratadoAnalisis.Chapter22.Fundamental

/-! §§22.3–4. Primitivas, subintervalos e integración por partes. -/

namespace TratadoAnalisis.Chapter22

universe u

open Chapter12 Chapter13 Chapter14 Chapter15 Chapter16 Chapter17 Chapter18 Chapter19 Chapter20 Chapter21

noncomputable section

variable {F : OrderedFieldData.{u}} {A B D E : Set (El F)} {a b c L M x y : El F}

variable (em : ∀ p : Prop, p ∨ ¬p) (C : Complete F)
variable {f : RFun D} {g k u v P Q : RFun (closedSegment a b)}
variable {p q : Point (closedSegment a b)}
include em C

theorem Primitive.increment (h : Primitive f g) (hi : HasIntegral f p.val q.val L) :
    L = g q - g p :=
  hi.determine em fun _ _ br => primitive_bracket em C h br p.property q.property

theorem Primitive.difference (h : Primitive f g) (t : Primitive f k)
    (p q : Point (closedSegment a b)) : g p - k p = g q - k q := by
  obtain ⟨_,hc,hd⟩ := h
  obtain ⟨_,tc,td⟩ := t
  have d : ∀ z : Point (closedSegment a b), z.val ∈ Chapter15.segment a b →
      Deriv (subFun g k) z 0 := by
    intro z hz
    have m := (hd z hz).sub em (td z hz)
    rwa [sub_same] at m
  apply (zero_iff_constant em C (hc.sub tc) (fun z hz => ⟨_,d z hz⟩)).mp _ p q
  intro z hz l hl
  exact hl.unique em (d z hz)

omit em C in
theorem Primitive.cont (h : Primitive f g) : Cont g := by
  obtain ⟨_,t,_⟩ := h
  exact t

omit em C in
theorem Primitive.deriv (h : Primitive P u) (hp : p.val ∈ Chapter15.segment a b) :
    Deriv u p (P p) := by
  obtain ⟨_,_,hd⟩ := h
  exact hd p hp

omit C in
theorem product_primitive (hu : Primitive P u) (hv : Primitive Q v) :
    Primitive (addFun (mulFun P v) (mulFun u Q)) (mulFun u v) :=
  ⟨Set.Subset.rfl,hu.cont.mul hv.cont,fun _ hp =>
    (hu.deriv hp).mul em (hv.deriv hp)⟩

theorem by_parts (hu : Primitive P u) (hv : Primitive Q v)
    (s : HasIntegral (mulFun P v) p.val q.val L)
    (t : HasIntegral (mulFun u Q) p.val q.val M) :
    L+M = u q*v q - u p*v p :=
  (product_primitive em hu hv).increment em C (p := p) (q := q) (s.add t)

theorem by_parts_cont (hu : Primitive P u) (hv : Primitive Q v) (hp : Cont P)
    (hq : Cont Q) (k : p.val ≤ q.val) :
    ∃ L M, HasIntegral (mulFun P v) p.val q.val L ∧ HasIntegral (mulFun u Q) p.val q.val M ∧
      L+M = u q*v q - u p*v p := by
  obtain ⟨l,hl⟩ := integrable_cont em C k (sub_closed p q) (hp.mul hv.cont)
  obtain ⟨m,hm⟩ := integrable_cont em C k (sub_closed p q) (hu.cont.mul hq)
  exact ⟨l,m,hl,hm,by_parts em C hu hv (p := p) (q := q) hl hm⟩

theorem integral_identity (h : a ≤ b) :
    HasIntegral (inclusion (closedSegment a b)) a b (half (b*b-a*a)) := by
  let I := closedSegment a b
  have hc : Cont (inclusion I) := (uniform_inclusion I).cont
  have prim : Primitive (constFun I 1) (inclusion I) :=
    ⟨Set.Subset.rfl,hc,fun _ hp => deriv_inclusion _ (segment_acc hp)⟩
  obtain ⟨l,t⟩ := integrable_cont em C h Set.Subset.rfl hc
  have s : HasIntegral (mulFun (constFun I 1) (inclusion I)) a b l :=
    t.congr Set.Subset.rfl fun x _ => (one_times x.val).symm
  have r : HasIntegral (mulFun (inclusion I) (constFun I 1)) a b l :=
    t.congr Set.Subset.rfl fun x _ => (times_one x.val).symm
  have e : l+l = b*b-a*a := by_parts em C prim prim (p := lo h) (q := hi h) s r
  have eq : l = half (b*b-a*a) := by
    apply times_cancel (ne_of_gt (two_pos F))
    rw [times_plus,times_one,e,times_plus,times_one,twice_half]
  exact eq ▸ t

end

end TratadoAnalisis.Chapter22
