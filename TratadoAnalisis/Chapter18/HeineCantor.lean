import TratadoAnalisis.Chapter18.Extrema

/-! §18.6. Se indexa la cubierta por todos los pares admisibles.
El mínimo de los radios se toma después de extraer una subcubierta. -/

namespace TratadoAnalisis.Chapter18

universe u

open Chapter12 Chapter13 Chapter14 Chapter15 Chapter16 Chapter17

noncomputable section

variable {F : OrderedFieldData.{u}} {D K : Set (El F)} {a b x y z : El F}
variable {f : RFun K} {ε : Rad F}

/-- La segunda componente es el radio de control. La bola que interviene
en la cubierta tiene la mitad de ese radio. -/
abbrev ControlPair (f : RFun K) (ε : Rad F) :=
  {p : Point K × Rad F // ∀ z : Point K, z.val ∈ ball p.1.val p.2 →
    f z ∈ ball (f p.1) (halfRadius ε)}

def controlBall (i : ControlPair f ε) := ball i.val.1.val (halfRadius i.val.2)

theorem control_cover (hf : Cont f) (ε : Rad F) :
    Covers K (controlBall (f := f) (ε := ε)) := by
  intro x hx
  obtain ⟨r, hr⟩ := hf ⟨x, hx⟩ (halfRadius ε)
  exact ⟨⟨(⟨x, hx⟩, r), hr⟩, center x (halfRadius r)⟩

private theorem half_chain (h : x ∈ ball y (halfRadius ε)) (k : y ∈ ball z (halfRadius ε)) :
    x ∈ ball z ε := by
  change mag (x - z) < ε.val
  rw [← sub_chain x y z]
  exact error_add h k

theorem control_pair (i : ControlPair f ε) (p q : Point K)
    (hq : q.val ∈ controlBall i) (h : p.val ∈ ball q.val (halfRadius i.val.2)) :
    f p ∈ ball (f q) ε := by
  have t := i.property p (half_chain h hq)
  have k := i.property q (smaller_ball (half_lt i.val.2.property).le hq)
  refine half_chain t ?_
  change mag (f i.val.1 - f q) < half ε.val
  rw [dist_symm]
  exact k

/-- La lista vacía sólo puede cubrir un dominio sin puntos. La prueba
no decide si el dominio es vacío antes de aplicar la compacidad. -/
theorem heine_cantor (hK : Compact K) (hf : Cont f) : Uniform f := by
  intro ε
  obtain ⟨l, hl⟩ := hK _ (fun _ => open_ball _ _) (control_cover hf ε)
  cases l with
  | nil =>
    refine ⟨unitRad F, fun _ q _ => ?_⟩
    obtain ⟨_, hi, _⟩ := hl _ q.property
    exact (List.not_mem_nil hi).elim
  | cons a l =>
    let r : ControlPair f ε → Rad F := fun i => halfRadius i.val.2
    obtain ⟨i, _, t⟩ := finite_min r (List.cons_ne_nil a l)
    refine ⟨r i, fun p q h => ?_⟩
    obtain ⟨j, hj, k⟩ := hl _ q.property
    exact control_pair j p q k (smaller_ball (t j hj) h)

theorem heine_cantor_restrict {g : RFun D} (hK : Compact K) (sub : K ⊆ D)
    (hg : ∀ p : Point K, ContAt g ⟨p.val, sub p.property⟩) :
    Uniform (restrictFun g sub) :=
  heine_cantor hK (fun p => (hg p).restrict sub p.property)

variable (em : ∀ p : Prop, p ∨ ¬p) (C : Complete F)

include em C in
theorem uniform_closed_bounded (hc : ClosedSet K) (hb : BoundedDomain K) (hf : Cont f) :
    Uniform f :=
  heine_cantor ((heine_borel em C).mpr ⟨hc, hb⟩) hf

include em C in
theorem uniform_closedSegment {g : RFun (closedSegment a b)} (hg : Cont g) :
    Uniform g :=
  heine_cantor (compact_closedSegment em C a b) hg

include em C in
theorem uniform_closed_restrict {g : RFun D} (hc : ClosedSet K) (hb : BoundedDomain K)
    (sub : K ⊆ D) (hg : Cont g) : Uniform (restrictFun g sub) :=
  uniform_closed_bounded em C hc hb (hg.restrict sub)

include em C in
/-- El recíproco sobre (0,1] impide omitir la hipótesis de cerradura. -/
theorem bounded_alone :
    BoundedDomain (unitDomain F) ∧ ¬ ClosedSet (unitDomain F) ∧
    Cont (unitRecip F) ∧ ¬ Uniform (unitRecip F) := by
  have h : BoundedDomain (unitDomain F) := ⟨0, 1, fun _ k => ⟨k.1.le, k.2⟩⟩
  exact ⟨h, fun k => unitRecip_not_uniform F (uniform_closed_bounded em C k h
    (continuous_unitRecip F)), continuous_unitRecip F, unitRecip_not_uniform F⟩

/-- Sobre la recta cerrada y no acotada, la inclusión es uniforme y el
cuadrado sólo es continuo. -/
theorem closed_alone (F : OrderedFieldData.{u}) :
    ClosedSet (Set.univ : Set (El F)) ∧ ¬ BoundedDomain (Set.univ : Set (El F)) ∧
    Cont (squareFun F) ∧ ¬ Uniform (squareFun F) ∧
    Uniform (inclusion (Set.univ : Set (El F))) :=
  ⟨closed_all F, fun t => line_unbounded F (bounded_inclusion_iff.mp t),
    continuous_square F, square_not_uniform F, uniform_inclusion _⟩

theorem subset_nonzero {g : RFun D} (sub : K ⊆ D) (hz : ∀ x, restrictFun g sub x ≠ 0) :
    K ⊆ nonzeroDomain g := fun x h => ⟨sub h, hz ⟨x, h⟩⟩

include em C in
/-- Tras restringir a K, los dominios efectivos de §17.6.4 contienen
todos los puntos de K. Las dos restricciones finales tienen dominio K. -/
theorem uniform_compact_quotients {g h : RFun D} (hK : Compact K) (hne : K.Nonempty)
    (sub : K ⊆ D) (hg : Cont g) (hh : Cont h) (hz : ∀ x, restrictFun h sub x ≠ 0) :
    (∃ m, 0 < m ∧ ∀ x, m ≤ mag (restrictFun h sub x)) ∧
    Uniform (restrictFun (reciprocalFun h) (subset_nonzero sub hz)) ∧
    Uniform (restrictFun (quotientFun g h) (subset_nonzero sub hz)) := by
  have u := heine_cantor hK (hg.restrict sub)
  have v := heine_cantor hK (hh.restrict sub)
  have b := bounded_on_compact em C hK (hg.restrict sub)
  obtain ⟨m, p, t⟩ := compact_separation em C hK hne (hh.restrict sub) hz
  have s : Separated (restrictFun h sub) :=
    ⟨m, p, fun x => t ⟨_, nonzero_sub _ x.property⟩⟩
  have k : K ⊆ nonzeroDomain (restrictFun h sub) := fun x hx => ⟨hx, hz ⟨x, hx⟩⟩
  exact ⟨⟨m, p, t⟩, (v.reciprocal s).restrict k, (u.quotient v b s).restrict k⟩

end

end TratadoAnalisis.Chapter18
