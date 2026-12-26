import TratadoAnalisis.Chapter16.Finite
import TratadoAnalisis.Chapter16.SequenceGraphs
import TratadoAnalisis.Chapter16.RationalSign
import TratadoAnalisis.Chapter16.Quotient
import TratadoAnalisis.Chapter16.EffectiveExample
import TratadoAnalisis.Chapter16.TailSides
import TratadoAnalisis.Chapter16.Numerals

/-! Capítulo 16. Límites de funciones. Entrada pública y operaciones como triples. -/

namespace TratadoAnalisis.Chapter16

universe u

open Chapter12 Chapter13 Chapter14 Chapter15

noncomputable section

variable {F : OrderedFieldData.{u}} {A B D : Set (El F)} {a b x y z L M : El F}

open Foundations.FunctionTriple Foundations.FunctionSpace

/-- Un representante conserva el dominio exacto, el codominio y todos los valores. -/
def Represents (f : RFun D) (t : ZFSet.{u}) :=
  IsFunctionTriple (encode D) F.S t ∧
    ∀ x : Point D, FunctionValue (encode D) F.S t (argument x) (f x).val

/-- §16.3.2. Los dos últimos triples tienen dominio restringido al denominador no nulo. -/
theorem operation_graphs (f g : RFun D) (c : El F) :
    (∃! t, Represents (addFun f g) t) ∧
    (∃! t, Represents (subFun f g) t) ∧
    (∃! t, Represents (scaleFun c f) t) ∧
    (∃! t, Represents (mulFun f g) t) ∧
    (∃! t, Represents (absFun f) t) ∧
    (∃! t, Represents (reciprocalFun g) t) ∧
    (∃! t, Represents (quotientFun f g) t) :=
  ⟨funTriple_unique _, funTriple_unique _, funTriple_unique _, funTriple_unique _,
    funTriple_unique _, funTriple_unique _, funTriple_unique _⟩

end

end TratadoAnalisis.Chapter16
