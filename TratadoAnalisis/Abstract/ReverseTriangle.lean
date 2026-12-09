import TratadoAnalisis.Abstract.AbsoluteValue
import TratadoAnalisis.Abstract.AddOrderReflection0008

/-!
# Desigualdad triangular inversa

TA-COR-00010 (Corolario 4.2.4). Las diferencias se expresan por
sus ecuaciones aditivas en el cuerpo ordenado relacional. No se
introduce una operación global de resta ni se escogen valores globalmente.
-/

namespace TratadoAnalisis.AbstractCompleteness.AbsoluteValue

universe u

open TratadoAnalisis.AbstractCompleteness.Manual0008
open TratadoAnalisis.Dedekind.FieldPredicates

variable {F zero one : ZFSet.{u}}
variable {add mul : ZFSet.{u} → ZFSet.{u} → ZFSet.{u} → Prop}
variable {le : ZFSet.{u} → ZFSet.{u} → Prop}

/-- De d + y = x se obtiene (-d) + x = y. -/
private theorem reverse_difference
    (h : IsOrderedFieldFoundational F zero one add mul le)
    {x y d nd : ZFSet.{u}} (hx : x ∈ F) (hy : y ∈ F)
    (hn : IsAdditiveOpposite F zero add d nd) (hdy : add d y x) :
    add nd x y := by
  have hg := h.1.1
  obtain ⟨v, ⟨_, hv⟩, _⟩ := hg.1 nd hn.2.1 x hx
  have he : y = v := hg.2.2.1 nd d y zero y x v hn.2.1 hn.1 hy
    hn.2.2.2 (hg.2.2.2.2.1 y hy).2 hdy hv
  rw [he]
  exact hv

/-- La triangular aplicada a x = (x - y) + y, seguida de cancelación de orden. -/
private theorem one_sided_difference
    (h : IsOrderedFieldFoundational F zero one add mul le)
    {x y d a b r e : ZFSet.{u}}
    (ha : IsAbsoluteValue F zero add le x a)
    (hb : IsAbsoluteValue F zero add le y b)
    (hr : IsAbsoluteValue F zero add le d r)
    (he : e ∈ F) (hd : add d y x) (hab : add e b a) : le e r := by
  have haF := (absolute_mem ha).2
  have hbF := (absolute_mem hb).2
  have hrF := (absolute_mem hr).2
  obtain ⟨s, ⟨hs, hrs⟩, _⟩ := h.1.1.1 r hrF b hbF
  have hle := TA_THM_00035_triangle h hr hb ha hs hd hrs
  exact rel_add_reflect_le_manual F zero one add mul le e r b a s
    h he hrF hbF haF hs hab hrs hle

/--
TA-COR-00010: | |x| - |y| | ≤ |x - y|.
Los testigos d y e representan x - y y |x| - |y|, respectivamente.
-/
theorem TA_COR_00010_reverse_triangle
    (h : IsOrderedFieldFoundational F zero one add mul le)
    {x y d e a b r c : ZFSet.{u}}
    (ha : IsAbsoluteValue F zero add le x a)
    (hb : IsAbsoluteValue F zero add le y b)
    (hr : IsAbsoluteValue F zero add le d r)
    (hc : IsAbsoluteValue F zero add le e c)
    (hd : add d y x) (he : add e b a) : le c r := by
  have hUpper := one_sided_difference h ha hb hr (absolute_mem hc).1 hd he
  have hc' := hc
  obtain ⟨ne, hne, _, _, _, _⟩ := hc'
  obtain ⟨nd, hnd, hrF, hcase, hdr, hndr⟩ := hr
  have hrNeg : IsAbsoluteValue F zero add le nd r :=
    ⟨d, opposite_symm_manual F zero add d nd hnd, hrF,
      hcase.elim Or.inr Or.inl, hndr, hdr⟩
  have hdNeg := reverse_difference h (absolute_mem ha).1 (absolute_mem hb).1 hnd hd
  have heNeg := reverse_difference h (absolute_mem ha).2 (absolute_mem hb).2 hne he
  have hOther := one_sided_difference h hb ha hrNeg hne.2.1 hdNeg heNeg
  exact (absolute_upper_iff h hne hc hrF).mpr ⟨hUpper, hOther⟩

private theorem difference_exists
    (h : IsOrderedFieldFoundational F zero one add mul le)
    {x y : ZFSet.{u}} (hx : x ∈ F) (hy : y ∈ F) :
    ∃ d : ZFSet.{u}, d ∈ F ∧ add d y x := by
  obtain ⟨ny, hny, hyn, hnyy⟩ := h.1.1.2.2.2.2.2 y hy
  obtain ⟨d, ⟨hd, hsum⟩, _⟩ := h.1.1.1 ny hny x hx
  have hop : IsAdditiveOpposite F zero add ny y := ⟨hny, hy, hnyy, hyn⟩
  exact ⟨d, hd, add_commutes h hy hd (reverse_difference h hd hx hop hsum)⟩

/-- Para cada par del cuerpo se pueden construir todos los valores de la desigualdad. -/
theorem TA_COR_00010_reverse_triangle_exists
    (h : IsOrderedFieldFoundational F zero one add mul le)
    {x y : ZFSet.{u}} (hx : x ∈ F) (hy : y ∈ F) :
    ∃ d e a b r c : ZFSet.{u},
      add d y x ∧ add e b a ∧
      IsAbsoluteValue F zero add le x a ∧ IsAbsoluteValue F zero add le y b ∧
      IsAbsoluteValue F zero add le d r ∧ IsAbsoluteValue F zero add le e c ∧ le c r := by
  obtain ⟨a, ha, _⟩ := TA_DEF_00071_absolute_exists_unique h hx
  obtain ⟨b, hb, _⟩ := TA_DEF_00071_absolute_exists_unique h hy
  obtain ⟨d, hdF, hd⟩ := difference_exists h hx hy
  obtain ⟨e, heF, he⟩ := difference_exists h (absolute_mem ha).2 (absolute_mem hb).2
  obtain ⟨r, hr, _⟩ := TA_DEF_00071_absolute_exists_unique h hdF
  obtain ⟨c, hc, _⟩ := TA_DEF_00071_absolute_exists_unique h heF
  exact ⟨d, e, a, b, r, c, hd, he, ha, hb, hr, hc,
    TA_COR_00010_reverse_triangle h ha hb hr hc hd he⟩

end TratadoAnalisis.AbstractCompleteness.AbsoluteValue
