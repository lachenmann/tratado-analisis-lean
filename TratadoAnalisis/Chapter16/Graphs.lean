import TratadoAnalisis.Chapter16.Core

/-! §§16.1–4. Triples sobre partes del cuerpo e imagen de una bola perforada. -/

namespace TratadoAnalisis.Chapter16

universe u

open Chapter12 Chapter13 Chapter14 Chapter15

noncomputable section

variable {F : OrderedFieldData.{u}} {A B D : Set (El F)} {a b x y z L M : El F}

open Foundations.FunctionTriple Foundations.FunctionSpace Foundations.RelationalFunctions
open Foundations.FunctionImage

def argument (x : Point D) := x.val.val
def funTriple (f : RFun D) := descend (encode D) argument f

theorem argument_mem (x : Point D) : argument x ∈ encode D := mem_encode.mpr x.property

theorem arguments_cover (D : Set (El F)) : ∀ v ∈ encode D, ∃ x : Point D, v = argument x := by
  intro v hv
  obtain ⟨x, hx, rfl⟩ := (ZFSet.mem_sep.mp hv).2
  exact ⟨⟨_, hx⟩, rfl⟩

theorem funTriple_function (f : RFun D) : IsFunctionTriple (encode D) F.S (funTriple f) :=
  descend_isFunction (arguments_cover D) (fun _ _ e => congrArg f (Subtype.ext (El.ext e)))

theorem funTriple_value (f : RFun D) (x : Point D) :
    FunctionValue (encode D) F.S (funTriple f) (argument x) (f x).val :=
  descend_value x (argument_mem x)

theorem funTriple_unique (f : RFun D) :
    ∃! g, IsFunctionTriple (encode D) F.S g ∧
      ∀ x : Point D, FunctionValue (encode D) F.S g (argument x) (f x).val :=
  ⟨_, ⟨funTriple_function f, funTriple_value f⟩, fun _ h =>
    descend_unique (funTriple_function f) h.1 h.2⟩

def readFun {g : ZFSet.{u}} (h : IsFunctionTriple (encode D) F.S g) : RFun D :=
  fun x => readValue h (argument_mem x)

theorem read_triple (f : RFun D) : readFun (funTriple_function f) = f :=
  funext fun x => read_eq _ _ (funTriple_value f x)

theorem triple_read {g : ZFSet.{u}} (h : IsFunctionTriple (encode D) F.S g) :
    funTriple (readFun h) = g :=
  (descend_unique (funTriple_function (readFun h)) h (fun x =>
    read_spec (F := F) h (argument_mem x))).symm

theorem restrict_value (f : RFun D) (h : A ⊆ D) (x : Point A) (v : ZFSet.{u}) :
    FunctionValue (encode A) F.S (funTriple (restrictFun f h)) (argument x) v ↔
    FunctionValue (encode D) F.S (funTriple f) (argument x) v :=
  common_value (funTriple_function _) (funTriple_function f)
    (funTriple_value (restrictFun f h) x) (funTriple_value f ⟨x.val, h x.property⟩)

/- Cambio de codominio sin alterar los pares del grafo de un descenso.
Se aplica tanto a funciones reales como a sucesiones admisibles. -/
variable {X : Type*} {I : ZFSet.{u}} {p : X → ZFSet.{u}} {v : X → El F}

def intoPart (I : ZFSet.{u}) (p : X → ZFSet.{u}) (v : X → El F) (D : Set (El F)) :=
  functionTriple I (encode D) (relationGraph I F.S
    (fun i y => ∃ x, i = p x ∧ y = (v x).val))

theorem intoPart_function (h : IsFunctionTriple I F.S (descend I p v))
    (k : ∀ x, v x ∈ D) : IsFunctionTriple I (encode D) (intoPart I p v D) := by
  have t := TA_DEF_00018_functionTriple_iff.mp h
  apply TA_DEF_00018_functionTriple_iff.mpr
  constructor
  · intro z hz
    obtain ⟨i, hi, y, _, e, x, _, rfl⟩ := (ZFSet.mem_sep.mp hz).2
    exact ⟨i, hi, _, mem_encode.mpr (k x), e⟩
  · intro i hi
    obtain ⟨y, hy, u⟩ := t.2 i hi
    obtain ⟨_, _, x, _, e⟩ := mem_relationGraph_iff.mp hy.2
    refine ⟨y, ⟨e.symm ▸ mem_encode.mpr (k x), hy.2⟩, ?_⟩
    exact fun w a => u w ⟨encoded_sub D a.1, a.2⟩

theorem intoPart_value (x : X) (hi : p x ∈ I) :
    FunctionValue I (encode D) (intoPart I p v D) (p x) (v x).val :=
  (functionValue_iff_graph rfl).mpr
    (mem_relationGraph_iff.mpr ⟨hi, (v x).mem, x, rfl, rfl⟩)

def punctured (D : Set (El F)) (a : El F) (r : Rad F) :=
  D ∩ (ball a r \ {a})

def imageBall (f : RFun D) (a : El F) (r : Rad F) :=
  functionImage (encode D) F.S (funTriple f) (encode (punctured D a r))

theorem image_ball_iff {f : RFun D} {r ε : Rad F} :
    imageBall f a r ⊆ encode (ball L ε) ↔
      ∀ x : Point D, x.val ≠ a → x.val ∈ ball a r → f x ∈ ball L ε := by
  constructor
  · intro h x k b
    exact mem_encode.mp (h (mem_functionImage_iff.mpr
      ⟨(f x).mem, x.val.val, mem_encode.mpr ⟨x.property, b, k⟩, funTriple_value f x⟩))
  · intro h y hy
    obtain ⟨_, u, hu, e⟩ := mem_functionImage_iff.mp hy
    obtain ⟨x, ⟨hx, b, k⟩, rfl⟩ := (ZFSet.mem_sep.mp hu).2
    let t : Point D := ⟨x, hx⟩
    rw [functionValue_unique (TA_PRO_00014_mem_functionSpace_iff.mpr (funTriple_function f))
      (argument_mem t) e (funTriple_value f t)]
    exact mem_encode.mpr (h t k b)

theorem limit_image_iff {f : RFun D} (ha : a ∈ derived D) :
    HasLimit f a L ↔ ∀ ε : Rad F, ∃ δ : Rad F, imageBall f a δ ⊆ encode (ball L ε) := by
  constructor
  · intro h ε
    obtain ⟨δ, k⟩ := h.2 ε
    exact ⟨δ, image_ball_iff.mpr k⟩
  · refine fun h => ⟨ha, fun ε => ?_⟩
    obtain ⟨δ, k⟩ := h ε
    exact ⟨δ, image_ball_iff.mp k⟩

end

end TratadoAnalisis.Chapter16
