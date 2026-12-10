import TratadoAnalisis.Naturals.OrderedArithmetic

/-!
# Compatibilidad del orden natural y mínimo constructivo

Los enunciados conciernen a los grafos canónicos y a subconjuntos de `omegaTA`.
La búsqueda acotada usa códigos suministrados, sin extraer un código
computable a partir de un conjunto arbitrario.
-/

namespace TratadoAnalisis.Naturals.Chapter01OrderedLaws

universe u

open TratadoAnalisis.Naturals.Foundational
open TratadoAnalisis.Naturals.ArithmeticBridge
open TratadoAnalisis.Naturals.OrderedArithmetic
open TratadoAnalisis.Integers.Order
open TratadoAnalisis.AbstractCompleteness.Manual0008

/-- §1.6.6: trasladar por el mismo sumando conserva el orden. -/
theorem natAdd_le_add_right
    {a b c ac bc : ZFSet.{u}} (hc : c ∈ omegaTA) (hab : NatLETA a b)
    (hac : NatAddRel a c ac) (hbc : NatAddRel b c bc) :
    NatLETA ac bc := by
  obtain ⟨A, rfl⟩ := exists_natEncode_eq_of_mem hab.1
  obtain ⟨B, rfl⟩ := exists_natEncode_eq_of_mem hab.2.1
  obtain ⟨C, rfl⟩ := exists_natEncode_eq_of_mem hc
  have eac := natAddGraph_natEncode_value_iff.mp hac
  have ebc := natAddGraph_natEncode_value_iff.mp hbc
  rw [eac, ebc]
  exact (NatLETA_natEncode_iff _ _).mpr
    (Nat.add_le_add_right ((NatLETA_natEncode_iff A B).mp hab) C)

/-- §1.6.6: la traslación también conserva el orden estricto. -/
theorem natAdd_lt_add_right
    {a b c ac bc : ZFSet.{u}} (hc : c ∈ omegaTA)
    (hab : StrictFromLeManual NatLETA a b)
    (hac : NatAddRel a c ac) (hbc : NatAddRel b c bc) :
    StrictFromLeManual NatLETA ac bc := by
  obtain ⟨A, rfl⟩ := exists_natEncode_eq_of_mem hab.1.1
  obtain ⟨B, rfl⟩ := exists_natEncode_eq_of_mem hab.1.2.1
  obtain ⟨C, rfl⟩ := exists_natEncode_eq_of_mem hc
  have eac := natAddGraph_natEncode_value_iff.mp hac
  have ebc := natAddGraph_natEncode_value_iff.mp hbc
  rw [eac, ebc]
  exact (natEncode_strict_iff _ _).mpr
    (Nat.add_lt_add_right ((natEncode_strict_iff A B).mp hab) C)

/-- §1.6.8: multiplicar por un natural conserva el orden. -/
theorem natMul_le_mul_right
    {a b c ac bc : ZFSet.{u}} (hc : c ∈ omegaTA) (hab : NatLETA a b)
    (hac : NatMulRel a c ac) (hbc : NatMulRel b c bc) :
    NatLETA ac bc := by
  obtain ⟨A, rfl⟩ := exists_natEncode_eq_of_mem hab.1
  obtain ⟨B, rfl⟩ := exists_natEncode_eq_of_mem hab.2.1
  obtain ⟨C, rfl⟩ := exists_natEncode_eq_of_mem hc
  have eac := natMulGraph_natEncode_value_iff.mp hac
  have ebc := natMulGraph_natEncode_value_iff.mp hbc
  rw [eac, ebc]
  exact (NatLETA_natEncode_iff _ _).mpr
    (Nat.mul_le_mul_right C ((NatLETA_natEncode_iff A B).mp hab))

/-- §1.6.8: un factor no nulo conserva el orden estricto. -/
theorem natMul_lt_mul_right
    {a b c ac bc : ZFSet.{u}} (hc : c ∈ omegaTA) (hc0 : c ≠ ∅)
    (hab : StrictFromLeManual NatLETA a b)
    (hac : NatMulRel a c ac) (hbc : NatMulRel b c bc) :
    StrictFromLeManual NatLETA ac bc := by
  obtain ⟨A, rfl⟩ := exists_natEncode_eq_of_mem hab.1.1
  obtain ⟨B, rfl⟩ := exists_natEncode_eq_of_mem hab.1.2.1
  obtain ⟨C, rfl⟩ := exists_natEncode_eq_of_mem hc
  have eac := natMulGraph_natEncode_value_iff.mp hac
  have ebc := natMulGraph_natEncode_value_iff.mp hbc
  rw [eac, ebc]
  have hC : 0 < C := Nat.pos_of_ne_zero (fun e => hc0 (congrArg (fun n => (natEncode n : ZFSet.{u})) e))
  exact (natEncode_strict_iff _ _).mpr
    (Nat.mul_lt_mul_of_pos_right ((natEncode_strict_iff A B).mp hab) hC)

/-- Búsqueda ascendente, inclusive en el extremo superior. -/
def firstNatCode (test : Nat → Bool) : Nat → Option Nat
  | 0 => if test 0 then some 0 else none
  | n + 1 =>
    match firstNatCode test n with
    | some m => some m
    | none => if test (n + 1) then some (n + 1) else none

/-- La búsqueda devuelve el primer acierto o certifica la ausencia
    de aciertos hasta la cota inclusive. -/
theorem firstNatCode_spec (test : Nat → Bool) (b : Nat) :
    match firstNatCode test b with
    | some m => test m = true ∧ m ≤ b ∧ ∀ k : Nat, k < m → test k = false
    | none => ∀ k : Nat, k ≤ b → test k = false := by
  induction b with
  | zero =>
    cases h0 : test 0 with
    | false =>
      have hf : firstNatCode test 0 = none := by simp [firstNatCode, h0]
      rw [hf]
      intro k hk
      have he : k = 0 := by omega
      simpa only [he] using h0
    | true =>
      have hf : firstNatCode test 0 = some 0 := by simp [firstNatCode, h0]
      rw [hf]
      exact ⟨h0, Nat.le_refl 0, fun k hk => (Nat.not_lt_zero k hk).elim⟩
  | succ b ih =>
    cases h : firstNatCode test b with
    | some m =>
      rw [h] at ih
      have hf : firstNatCode test (b + 1) = some m := by simp [firstNatCode, h]
      rw [hf]
      exact ⟨ih.1, Nat.le_succ_of_le ih.2.1, ih.2.2⟩
    | none =>
      rw [h] at ih
      cases hn : test (b + 1) with
      | false =>
        have hf : firstNatCode test (b + 1) = none := by simp [firstNatCode, h, hn]
        rw [hf]
        intro k hk
        rcases Nat.lt_trichotomy k (b + 1) with hlt | he | hgt
        · exact ih k (by omega)
        · simpa only [he] using hn
        · omega
      | true =>
        have hf : firstNatCode test (b + 1) = some (b + 1) := by simp [firstNatCode, h, hn]
        rw [hf]
        exact ⟨hn, Nat.le_refl _, fun k hk => ih k (by omega)⟩

/-- La disyunción de membresía basta para disponer, en una prueba de
    existencia, de un test correcto en cada prefijo finito. -/
theorem exists_boundedNatCodeTest (P : Nat → Prop)
    (hP : ∀ k, P k ∨ ¬P k) (b : Nat) :
    ∃ test : Nat → Bool, ∀ k, k ≤ b → (test k = true ↔ P k) := by
  induction b with
  | zero =>
    rcases hP 0 with hp | hn
    · refine ⟨fun _ => true, ?_⟩
      intro k hk
      have he : k = 0 := by omega
      subst k
      exact ⟨fun _ => hp, fun _ => rfl⟩
    · refine ⟨fun _ => false, ?_⟩
      intro k hk
      have he : k = 0 := by omega
      subst k
      constructor
      · intro h
        cases h
      · intro hp
        exact (hn hp).elim
  | succ b ih =>
    obtain ⟨test, ht⟩ := ih
    have extend (v : Bool) (hv : v = true ↔ P (b + 1)) :
        ∃ next : Nat → Bool, ∀ k, k ≤ b + 1 → (next k = true ↔ P k) := by
      refine ⟨fun k => if k = b + 1 then v else test k, ?_⟩
      intro k hk
      change (if k = b + 1 then v else test k) = true ↔ P k
      by_cases he : k = b + 1
      · rw [if_pos he, he]
        exact hv
      · rw [if_neg he]
        exact ht k (by omega)
    rcases hP (b + 1) with hp | hn
    · exact extend true ⟨fun _ => hp, fun _ => rfl⟩
    · apply extend false
      constructor
      · intro h
        cases h
      · intro hp
        exact (hn hp).elim

/-- §1.6.14, versión ejecutable: un test correcto en el prefijo dado
    devuelve un código cuya representación es mínima en todo el conjunto. -/
theorem firstNatCode_minimum {A : ZFSet.{u}} (hA : A ⊆ omegaTA)
    (test : Nat → Bool) (b : Nat) (hb : natEncode b ∈ A)
    (ht : ∀ k, k ≤ b → (test k = true ↔ natEncode k ∈ A)) :
    ∃ m : Nat, firstNatCode test b = some m ∧ natEncode m ∈ A ∧
      natEncode m ∈ succ (natEncode b) ∧
      ∀ x : ZFSet.{u}, x ∈ A → NatLETA (natEncode m) x := by
  have hspec := firstNatCode_spec test b
  cases h : firstNatCode test b with
  | none =>
    rw [h] at hspec
    have hbad := (ht b (Nat.le_refl b)).mpr hb
    rw [hspec b (Nat.le_refl b)] at hbad
    cases hbad
  | some m =>
    rw [h] at hspec
    have hmb := hspec.2.1
    refine ⟨m, rfl, (ht m hmb).mp hspec.1, ?_, ?_⟩
    · exact (natEncode_mem_natEncode_iff m (b + 1)).mpr (by omega)
    · intro x hx
      obtain ⟨X, rfl⟩ := exists_natEncode_eq_of_mem (hA hx)
      apply (NatLETA_natEncode_iff m X).mpr
      rcases Nat.lt_trichotomy X m with hlt | he | hgt
      · have hX := (ht X (by omega)).mpr hx
        rw [hspec.2.2 X hlt] at hX
        cases hX
      · omega
      · omega

/-- §1.6.14, forma conjuntista: con un testigo y decisión local
    hay un mínimo en el sucesor del testigo, sin tercero excluido global. -/
theorem nat_well_order_of_decidable_membership
    {A a : ZFSet.{u}} (hA : A ⊆ omegaTA) (ha : a ∈ A)
    (hdec : ∀ n : ZFSet.{u}, n ∈ omegaTA → n ∈ A ∨ n ∉ A) :
    ∃ m : ZFSet.{u}, m ∈ A ∧ m ∈ succ a ∧
      ∀ x : ZFSet.{u}, x ∈ A → NatLETA m x := by
  obtain ⟨b, rfl⟩ := exists_natEncode_eq_of_mem (hA ha)
  obtain ⟨test, ht⟩ := exists_boundedNatCodeTest (fun k => natEncode k ∈ A)
    (fun k => hdec _ (natEncode_mem_omegaTA k)) b
  obtain ⟨m, _, hm, hmb, hmin⟩ := firstNatCode_minimum hA test b ha ht
  exact ⟨natEncode m, hm, hmb, hmin⟩

end TratadoAnalisis.Naturals.Chapter01OrderedLaws
