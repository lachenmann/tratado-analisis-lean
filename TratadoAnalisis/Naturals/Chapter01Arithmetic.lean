import TratadoAnalisis.Naturals.OrderedArithmetic

/-!
# Capítulo 1 — leyes de los grafos de suma y producto

Los enunciados usan los grafos de recursión sobre `omegaTA`. Los códigos
`Nat` son testigos locales en las pruebas, no un nuevo portador ni una
inversa de `natEncode`.
-/

namespace TratadoAnalisis.Naturals.Chapter01Arithmetic

universe u

open TratadoAnalisis.Naturals.Foundational
open TratadoAnalisis.Naturals.ArithmeticBridge
open TratadoAnalisis.Naturals.OrderedArithmetic
open TratadoAnalisis.Naturals.Recursion

/-- §1.4.2: el cero es neutro por la izquierda. -/
theorem natAdd_zero_left {n : ZFSet.{u}} (hn : n ∈ omegaTA) :
    NatAddRel ∅ n n := by
  obtain ⟨N, rfl⟩ := exists_natEncode_eq_of_mem hn
  have h : NatAddRel (natEncode 0 : ZFSet.{u}) (natEncode N)
      (natEncode (0 + N)) := natAddGraph_natEncode 0 N
  simpa only [natEncode_zero, Nat.zero_add] using h

/-- §1.4.3: el sucesor en el primer sumando pasa al resultado. -/
theorem natAdd_succ_left {m n z : ZFSet.{u}}
    (hm : m ∈ omegaTA) (hn : n ∈ omegaTA) (h : NatAddRel m n z) :
    NatAddRel (succ m) n (succ z) := by
  obtain ⟨M, rfl⟩ := exists_natEncode_eq_of_mem hm
  obtain ⟨N, rfl⟩ := exists_natEncode_eq_of_mem hn
  have ez := natAddGraph_natEncode_value_iff.mp h
  subst z
  have hs : NatAddRel (natEncode (M + 1) : ZFSet.{u}) (natEncode N)
      (natEncode ((M + 1) + N)) := natAddGraph_natEncode (M + 1) N
  have e : (M + 1) + N = (M + N) + 1 := Nat.succ_add M N
  rw [e] at hs
  simpa only [natEncode_succ] using hs

/-- §1.4.4: asociatividad de la suma de naturales conjuntistas. -/
theorem natAdd_assoc {a b c ab bc lhs rhs : ZFSet.{u}}
    (ha : a ∈ omegaTA) (hb : b ∈ omegaTA) (hc : c ∈ omegaTA)
    (hab : NatAddRel a b ab) (hbc : NatAddRel b c bc)
    (hl : NatAddRel ab c lhs) (hr : NatAddRel a bc rhs) :
    lhs = rhs := by
  obtain ⟨A, rfl⟩ := exists_natEncode_eq_of_mem ha
  obtain ⟨B, rfl⟩ := exists_natEncode_eq_of_mem hb
  obtain ⟨C, rfl⟩ := exists_natEncode_eq_of_mem hc
  have eab := natAddGraph_natEncode_value_iff.mp hab
  have ebc := natAddGraph_natEncode_value_iff.mp hbc
  subst ab
  subst bc
  have el := natAddGraph_natEncode_value_iff.mp hl
  have er := natAddGraph_natEncode_value_iff.mp hr
  exact el.trans ((congrArg (fun n : Nat => (natEncode n : ZFSet.{u}))
    (Nat.add_assoc A B C)).trans er.symm)

/-- §1.4.5: conmutatividad de la suma de naturales conjuntistas. -/
theorem natAdd_comm {a b ab ba : ZFSet.{u}}
    (ha : a ∈ omegaTA) (hb : b ∈ omegaTA)
    (hab : NatAddRel a b ab) (hba : NatAddRel b a ba) :
    ab = ba := by
  obtain ⟨A, rfl⟩ := exists_natEncode_eq_of_mem ha
  obtain ⟨B, rfl⟩ := exists_natEncode_eq_of_mem hb
  have el := natAddGraph_natEncode_value_iff.mp hab
  have er := natAddGraph_natEncode_value_iff.mp hba
  exact el.trans ((congrArg (fun n : Nat => (natEncode n : ZFSet.{u}))
    (Nat.add_comm A B)).trans er.symm)

/-- §1.4.6: resultados iguales permiten cancelar el sumando común. -/
theorem natAdd_cancel_right {a b c z : ZFSet.{u}}
    (ha : a ∈ omegaTA) (hb : b ∈ omegaTA) (hc : c ∈ omegaTA)
    (hac : NatAddRel a c z) (hbc : NatAddRel b c z) :
    a = b := by
  obtain ⟨A, rfl⟩ := exists_natEncode_eq_of_mem ha
  obtain ⟨B, rfl⟩ := exists_natEncode_eq_of_mem hb
  obtain ⟨C, rfl⟩ := exists_natEncode_eq_of_mem hc
  have el := natAddGraph_natEncode_value_iff.mp hac
  have er := natAddGraph_natEncode_value_iff.mp hbc
  have e : A + C = B + C := natEncode_injective (el.symm.trans er)
  exact congrArg (fun n : Nat => (natEncode n : ZFSet.{u})) (show A = B by omega)

/-- §1.4.7: la suma vale cero exactamente cuando ambos sumandos son cero. -/
theorem natAdd_zero_iff {a b : ZFSet.{u}}
    (ha : a ∈ omegaTA) (hb : b ∈ omegaTA) :
    NatAddRel a b ∅ ↔ a = ∅ ∧ b = ∅ := by
  constructor
  · intro h
    obtain ⟨A, rfl⟩ := exists_natEncode_eq_of_mem ha
    obtain ⟨B, rfl⟩ := exists_natEncode_eq_of_mem hb
    have ez : (natEncode (A + B) : ZFSet.{u}) = natEncode 0 :=
      (natAddGraph_natEncode_value_iff.mp h).symm
    have hzero : A + B = 0 := natEncode_injective ez
    have hA : A = 0 := by omega
    have hB : B = 0 := by omega
    exact ⟨by rw [hA, natEncode_zero], by rw [hB, natEncode_zero]⟩
  · rintro ⟨rfl, rfl⟩
    exact natAdd_zero_left omegaTA_isInductive.1

/-- §1.5.2: el cero absorbe el producto por la izquierda. -/
theorem natMul_zero_left {n : ZFSet.{u}} (hn : n ∈ omegaTA) :
    NatMulRel ∅ n ∅ := by
  obtain ⟨N, rfl⟩ := exists_natEncode_eq_of_mem hn
  have h : NatMulRel (natEncode 0 : ZFSet.{u}) (natEncode N)
      (natEncode (0 * N)) := natMulGraph_natEncode 0 N
  simpa only [Nat.zero_mul, natEncode_zero] using h

/-- §1.5.3: multiplicar el sucesor por `n` añade `n` al producto. -/
theorem natMul_succ_left {m n p z : ZFSet.{u}}
    (hm : m ∈ omegaTA) (hn : n ∈ omegaTA)
    (hp : NatMulRel m n p) (hz : NatAddRel p n z) :
    NatMulRel (succ m) n z := by
  obtain ⟨M, rfl⟩ := exists_natEncode_eq_of_mem hm
  obtain ⟨N, rfl⟩ := exists_natEncode_eq_of_mem hn
  have ep := natMulGraph_natEncode_value_iff.mp hp
  subst p
  have ez := natAddGraph_natEncode_value_iff.mp hz
  subst z
  have h : NatMulRel (natEncode (M + 1) : ZFSet.{u}) (natEncode N)
      (natEncode ((M + 1) * N)) := natMulGraph_natEncode (M + 1) N
  have e : (M + 1) * N = M * N + N := Nat.succ_mul M N
  rw [e] at h
  simpa only [natEncode_succ] using h

/-- §1.5.4: `succ ∅` es unidad multiplicativa por la izquierda. -/
theorem natMul_one_left {n : ZFSet.{u}} (hn : n ∈ omegaTA) :
    NatMulRel (succ ∅) n n := by
  have hzero : NatMulRel (∅ : ZFSet.{u}) n ∅ := natMul_zero_left hn
  exact natMul_succ_left omegaTA_isInductive.1 hn hzero (natAdd_zero_left hn)

/-- §1.5.4: `succ ∅` es unidad multiplicativa por la derecha. -/
theorem natMul_one_right {n : ZFSet.{u}} (hn : n ∈ omegaTA) :
    NatMulRel n (succ ∅) n := by
  exact natMulGraph_succ hn omegaTA_isInductive.1
    (natMulGraph_zero hn) (natAdd_zero_left hn)

/-- §1.5.8: distributividad del producto en el primer factor. -/
theorem natAdd_mul {a b c ab ac bc lhs rhs : ZFSet.{u}}
    (ha : a ∈ omegaTA) (hb : b ∈ omegaTA) (hc : c ∈ omegaTA)
    (hab : NatAddRel a b ab) (hac : NatMulRel a c ac) (hbc : NatMulRel b c bc)
    (hl : NatMulRel ab c lhs) (hr : NatAddRel ac bc rhs) :
    lhs = rhs := by
  obtain ⟨A, rfl⟩ := exists_natEncode_eq_of_mem ha
  obtain ⟨B, rfl⟩ := exists_natEncode_eq_of_mem hb
  obtain ⟨C, rfl⟩ := exists_natEncode_eq_of_mem hc
  have eab := natAddGraph_natEncode_value_iff.mp hab
  have eac := natMulGraph_natEncode_value_iff.mp hac
  have ebc := natMulGraph_natEncode_value_iff.mp hbc
  subst ab
  subst ac
  subst bc
  have el := natMulGraph_natEncode_value_iff.mp hl
  have er := natAddGraph_natEncode_value_iff.mp hr
  exact el.trans ((congrArg (fun n : Nat => (natEncode n : ZFSet.{u}))
    (Nat.add_mul A B C)).trans er.symm)

/-- §1.5.9: un producto es cero si y solo si alguno de sus factores es cero. -/
theorem natMul_zero_iff {a b : ZFSet.{u}}
    (ha : a ∈ omegaTA) (hb : b ∈ omegaTA) :
    NatMulRel a b ∅ ↔ a = ∅ ∨ b = ∅ := by
  constructor
  · intro h
    obtain ⟨A, rfl⟩ := exists_natEncode_eq_of_mem ha
    obtain ⟨B, rfl⟩ := exists_natEncode_eq_of_mem hb
    have ez : (natEncode (A * B) : ZFSet.{u}) = natEncode 0 :=
      (natMulGraph_natEncode_value_iff.mp h).symm
    have hzero : A * B = 0 := natEncode_injective ez
    cases A with
    | zero => exact Or.inl rfl
    | succ A =>
        cases B with
        | zero => exact Or.inr rfl
        | succ B =>
            rw [Nat.mul_succ] at hzero
            omega
  · rintro (rfl | rfl)
    · exact natMul_zero_left hb
    · exact natMulGraph_zero ha

end TratadoAnalisis.Naturals.Chapter01Arithmetic
