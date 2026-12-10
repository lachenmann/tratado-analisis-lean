import TratadoAnalisis.Naturals.Chapter01Foundations
import TratadoAnalisis.Naturals.Chapter01Arithmetic
import TratadoAnalisis.Naturals.Chapter01Order
import TratadoAnalisis.Naturals.Chapter01OrderedLaws

/-! La prueba de la API usa los grafos originales. La búsqueda se comprueba
también en el extremo de la cota, con varios aciertos y sin ninguno. -/

universe u

open TratadoAnalisis.Naturals.Foundational
open TratadoAnalisis.Naturals.ArithmeticBridge
open TratadoAnalisis.Naturals.OrderedArithmetic
open TratadoAnalisis.Naturals.Chapter01Arithmetic
open TratadoAnalisis.Naturals.Chapter01Order
open TratadoAnalisis.Naturals.Chapter01OrderedLaws
open TratadoAnalisis.Integers.Order

example : firstNatCode (fun n => n == 2 || n == 4) 4 = some 2 := rfl
example : firstNatCode (fun n => n == 4) 4 = some 4 := rfl
example : firstNatCode (fun n => n == 4) 3 = none := rfl
example : firstNatCode (fun _ => true) 0 = some 0 := rfl

example {a b : ZFSet.{u}} (ha : a ∈ omegaTA) (hb : b ∈ omegaTA) :
    NatLETA a b ↔ a ⊆ b :=
  natLETA_iff_subset ha hb

example {A a : ZFSet.{u}} (hA : A ⊆ omegaTA) (ha : a ∈ A)
    (hdec : ∀ n : ZFSet.{u}, n ∈ omegaTA → n ∈ A ∨ n ∉ A) :
    ∃ m : ZFSet.{u}, m ∈ A ∧ m ∈ succ a ∧
      ∀ x : ZFSet.{u}, x ∈ A → NatLETA m x :=
  nat_well_order_of_decidable_membership hA ha hdec

#print axioms TratadoAnalisis.Naturals.Chapter01Foundations.omegaTA_set_induction
#print axioms TratadoAnalisis.Naturals.Chapter01Foundations.restrictGraphFoundational_eq_inter
#print axioms TratadoAnalisis.Naturals.Chapter01Foundations.restrictGraphFoundational_exists_unique
#print axioms TratadoAnalisis.Naturals.Chapter01Arithmetic.natAdd_zero_left
#print axioms TratadoAnalisis.Naturals.Chapter01Arithmetic.natAdd_succ_left
#print axioms TratadoAnalisis.Naturals.Chapter01Arithmetic.natAdd_assoc
#print axioms TratadoAnalisis.Naturals.Chapter01Arithmetic.natAdd_comm
#print axioms TratadoAnalisis.Naturals.Chapter01Arithmetic.natAdd_cancel_right
#print axioms TratadoAnalisis.Naturals.Chapter01Arithmetic.natAdd_zero_iff
#print axioms TratadoAnalisis.Naturals.Chapter01Arithmetic.natMul_zero_left
#print axioms TratadoAnalisis.Naturals.Chapter01Arithmetic.natMul_succ_left
#print axioms TratadoAnalisis.Naturals.Chapter01Arithmetic.natMul_one_left
#print axioms TratadoAnalisis.Naturals.Chapter01Arithmetic.natMul_one_right
#print axioms TratadoAnalisis.Naturals.Chapter01Arithmetic.natAdd_mul
#print axioms TratadoAnalisis.Naturals.Chapter01Arithmetic.natMul_zero_iff
#print axioms TratadoAnalisis.Naturals.Chapter01Order.natLETA_iff_subset
#print axioms TratadoAnalisis.Naturals.Chapter01Order.natStrict_iff_proper_subset
#print axioms TratadoAnalisis.Naturals.Chapter01Order.mem_add_succ
#print axioms TratadoAnalisis.Naturals.Chapter01Order.natStrongInduction
#print axioms TratadoAnalisis.Naturals.Chapter01OrderedLaws.firstNatCode
#print axioms TratadoAnalisis.Naturals.Chapter01OrderedLaws.firstNatCode_spec
#print axioms TratadoAnalisis.Naturals.Chapter01OrderedLaws.exists_boundedNatCodeTest
#print axioms TratadoAnalisis.Naturals.Chapter01OrderedLaws.firstNatCode_minimum
#print axioms TratadoAnalisis.Naturals.Chapter01OrderedLaws.natAdd_le_add_right
#print axioms TratadoAnalisis.Naturals.Chapter01OrderedLaws.natAdd_lt_add_right
#print axioms TratadoAnalisis.Naturals.Chapter01OrderedLaws.natMul_le_mul_right
#print axioms TratadoAnalisis.Naturals.Chapter01OrderedLaws.natMul_lt_mul_right
#print axioms TratadoAnalisis.Naturals.Chapter01OrderedLaws.nat_well_order_of_decidable_membership
