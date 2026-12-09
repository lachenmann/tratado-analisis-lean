import TratadoAnalisis.Abstract.ReverseTriangle

/-! Cotejo del enunciado relacional, caso de igualdad y auditoría axiomática. -/

universe u

open TratadoAnalisis.AbstractCompleteness.AbsoluteValue
open TratadoAnalisis.Dedekind.FieldPredicates

variable {F zero one : ZFSet.{u}}
variable {add mul : ZFSet.{u} → ZFSet.{u} → ZFSet.{u} → Prop}
variable {le : ZFSet.{u} → ZFSet.{u} → Prop}

/- Para cualquier elección de testigos de las operaciones, c ≤ r. -/
example (h : IsOrderedFieldFoundational F zero one add mul le)
    {x y d e a b r c : ZFSet.{u}}
    (ha : IsAbsoluteValue F zero add le x a)
    (hb : IsAbsoluteValue F zero add le y b)
    (hr : IsAbsoluteValue F zero add le d r)
    (hc : IsAbsoluteValue F zero add le e c)
    (hd : add d y x) (he : add e b a) : le c r :=
  TA_COR_00010_reverse_triangle h ha hb hr hc hd he

/- Dados solo x e y en el cuerpo, existen todos los testigos del enunciado. -/
example (h : IsOrderedFieldFoundational F zero one add mul le)
    {x y : ZFSet.{u}} (hx : x ∈ F) (hy : y ∈ F) :
    ∃ d e a b r c : ZFSet.{u},
      add d y x ∧ add e b a ∧
      IsAbsoluteValue F zero add le x a ∧ IsAbsoluteValue F zero add le y b ∧
      IsAbsoluteValue F zero add le d r ∧ IsAbsoluteValue F zero add le e c ∧ le c r :=
  TA_COR_00010_reverse_triangle_exists h hx hy

/- Si y = 0, el mismo valor a = |x| representa ambos lados de la desigualdad. -/
example (h : IsOrderedFieldFoundational F zero one add mul le)
    {x : ZFSet.{u}} (hx : x ∈ F) :
    ∃ a : ZFSet.{u}, IsAbsoluteValue F zero add le x a ∧
      IsAbsoluteValue F zero add le zero zero ∧ add x zero x ∧ add a zero a ∧ le a a := by
  obtain ⟨a, ha, _⟩ := TA_DEF_00071_absolute_exists_unique h hx
  have hz := h.1.1.2.1
  have hzle := h.2.1.1 zero hz
  have hzero : IsAbsoluteValue F zero add le zero zero :=
    ⟨zero, zero_opposite h, hz, Or.inl rfl, hzle, hzle⟩
  have hdx := (h.1.1.2.2.2.2.1 x hx).1
  have hda := (h.1.1.2.2.2.2.1 a (absolute_mem ha).2).1
  obtain ⟨c, hc, _⟩ := TA_DEF_00071_absolute_exists_unique h (absolute_mem ha).2
  rw [absolute_of_nonnegative h hc (absolute_nonnegative h ha)] at hc
  exact ⟨a, ha, hzero, hdx, hda, TA_COR_00010_reverse_triangle h ha hzero ha hc hdx hda⟩

#print axioms TA_COR_00010_reverse_triangle
#print axioms TA_COR_00010_reverse_triangle_exists
