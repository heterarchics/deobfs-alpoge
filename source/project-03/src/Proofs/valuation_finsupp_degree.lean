module
public import Mathlib

@[expose] public section

open Module IntermediateField
open scoped WithZero NNReal
noncomputable section
namespace valuation_derivation_degree.V

section
variable (k F : Type) [Field k] [Field F] [Algebra k F]

class transcendental_extension_class_valuation_derivation_degree : Prop where
  ex : ∃ t : F, Transcendental k t ∧ FiniteDimensional k⟮t⟯ F

def place_type_measure_minkowski_constructions := {v : Valuation F ℤᵐ⁰ //
  Function.Surjective v ∧ ∀ a : k, a ≠ 0 → v (algebraMap k F a) = 1}

abbrev derivation_structure_standard_etale_charts := place_type_measure_minkowski_constructions k F →₀ ℤ

variable {k F}

def place_type_measure_minkowski_constructions.valuation_log_val (P : place_type_measure_minkowski_constructions k F) (f : F) : ℤ := -WithZero.log (P.1 f)

abbrev scaled_base_point (P : place_type_measure_minkowski_constructions k F) : derivation_structure_standard_etale_charts k F := Finsupp.single P 1

open Classical in
def place_type_measure_minkowski_constructions.ev (P : place_type_measure_minkowski_constructions k F) (f : F) : k :=
  if h : ∃ a : k, P.1 (f - algebraMap k F a) < 1 then h.choose else 0

def place_type_measure_minkowski_constructions.u (P : place_type_measure_minkowski_constructions k F) : F := (P.2.1 (WithZero.exp (-1))).choose

variable (k) in
open Classical in
def monomial_weight (f : F) : derivation_structure_standard_etale_charts k F :=
  if h : (Function.support fun P : place_type_measure_minkowski_constructions k F => P.valuation_log_val f).Finite then
    Finsupp.ofSupportFinite _ h else 0

variable (k F) in
def valuation_span_submodule : Submodule ℤ (derivation_structure_standard_etale_charts k F) := .span ℤ (Set.range (monomial_weight k : F → derivation_structure_standard_etale_charts k F))

def bounded_functional_submodule (D : derivation_structure_standard_etale_charts k F) : Submodule k (place_type_measure_minkowski_constructions k F → F) where
  carrier := {α | ∀ P, P.1 (α P) ≤ WithZero.exp (D P)}
  add_mem' ha hb P := Valuation.map_add_le _ (ha P) (hb P)
  zero_mem' P := by simp
  smul_mem' c α ha P := by
    rcases eq_or_ne c 0 with rfl | hc
    · simp
    · simpa [Algebra.smul_def, P.2.2 c hc] using ha P

def bounded_element_submodule (D : derivation_structure_standard_etale_charts k F) : Submodule k F := (bounded_functional_submodule D).comap (LinearMap.pi fun _ => LinearMap.id)

def bounded_dimension (D : derivation_structure_standard_etale_charts k F) : ℕ := finrank k (bounded_element_submodule D)

variable (k F) in
def integral_covering_and_lifting (g : ℕ) : Prop := ∃ N : ℤ, ∀ D : derivation_structure_standard_etale_charts k F, N ≤ D.degree → (bounded_dimension D : ℤ) + g = D.degree + 1

variable (k F) in
open Classical in
def genus_2 : ℕ := if h : ∃ g, integral_covering_and_lifting k F g then h.choose else 0

structure differential_form_structure (ω : (place_type_measure_minkowski_constructions k F → F) →ₗ[k] k) (W : derivation_structure_standard_etale_charts k F) : Prop where
  const : ∀ f : F, ω (fun _ => f) = 0
  kill : ∀ D : derivation_structure_standard_etale_charts k F, (∀ α ∈ bounded_functional_submodule D, ω α = 0) ↔ D ≤ W

def v_degree_decomposition_property (W : derivation_structure_standard_etale_charts k F) : Prop :=
  ∀ D : derivation_structure_standard_etale_charts k F, (bounded_dimension D : ℤ) + genus_2 k F = D.degree + 1 + bounded_dimension (W - D)

def derivation_valuation_condition_valuation_derivation_degree (d : Derivation k F F) (W : derivation_structure_standard_etale_charts k F) : Prop := ∀ P : place_type_measure_minkowski_constructions k F, W P = -P.valuation_log_val (d P.u)

end

@[ext] structure field_extension_with_base_equiv (k F k' E : Type) [Field k] [Field F] [Algebra k F] [Field k'] [Field E]
    [Algebra k' E] where
  φ : F →+* E
  σ : k ≃+* k'
  comm : ∀ a, φ (algebraMap k F a) = algebraMap k' E (σ a)

section
variable {k F k' E k'' G : Type} [Field k] [Field F] [Algebra k F] [Field k'] [Field E] [Algebra k' E]
  [Field k''] [Field G] [Algebra k'' G]

def field_extension_with_base_equiv.comp (n : field_extension_with_base_equiv k' E k'' G) (m : field_extension_with_base_equiv k F k' E) : field_extension_with_base_equiv k F k'' G :=
  ⟨n.φ.comp m.φ, m.σ.trans n.σ, fun a => by simp [m.comm, n.comm]⟩

instance : Monoid (field_extension_with_base_equiv k F k F) where
  mul := field_extension_with_base_equiv.comp
  one := ⟨RingHom.id F, RingEquiv.refl k, fun _ => rfl⟩
  mul_assoc _ _ _ := rfl
  one_mul _ := rfl
  mul_one _ := rfl

def field_extension_with_base_equiv.linear_2 {E : Type} [Field E] [Algebra k E] (φ : F →ₐ[k] E) : field_extension_with_base_equiv k F k E :=
  ⟨φ, RingEquiv.refl k, φ.commutes⟩

def field_extension_with_base_equiv.field_extension_degree (m : field_extension_with_base_equiv k F k' E) : ℕ := finrank m.φ.fieldRange E

def field_extension_with_base_equiv.Over (m : field_extension_with_base_equiv k F k' E) (Q : place_type_measure_minkowski_constructions k' E) (P : place_type_measure_minkowski_constructions k F) : Prop :=
  ∀ f, Q.1 (m.φ f) ≤ 1 ↔ P.1 f ≤ 1

def field_extension_with_base_equiv.project_x [Nonempty (place_type_measure_minkowski_constructions k F)] (m : field_extension_with_base_equiv k F k' E) (Q : place_type_measure_minkowski_constructions k' E) : place_type_measure_minkowski_constructions k F :=
  Classical.epsilon (m.Over Q)

def field_extension_with_base_equiv.e [Nonempty (place_type_measure_minkowski_constructions k F)] (m : field_extension_with_base_equiv k F k' E) (Q : place_type_measure_minkowski_constructions k' E) : ℤ := Q.valuation_log_val (m.φ (m.project_x Q).u)

def field_extension_with_base_equiv.unramified_condition [Nonempty (place_type_measure_minkowski_constructions k F)] (m : field_extension_with_base_equiv k F k' E) : Prop := ∀ Q, m.e Q = 1

def field_extension_with_base_equiv.push [Nonempty (place_type_measure_minkowski_constructions k F)] (m : field_extension_with_base_equiv k F k' E) : derivation_structure_standard_etale_charts k' E →ₗ[ℤ] derivation_structure_standard_etale_charts k F :=
  Finsupp.lmapDomain ℤ ℤ m.project_x

def field_extension_with_base_equiv.pull [Nonempty (place_type_measure_minkowski_constructions k F)] (m : field_extension_with_base_equiv k F k' E) : derivation_structure_standard_etale_charts k F →ₗ[ℤ] derivation_structure_standard_etale_charts k' E :=
  Finsupp.linearCombination ℤ fun P => ∑ᶠ (Q) (_ : m.project_x Q = P), m.e Q • scaled_base_point Q

def field_extension_with_base_equiv.index_shift_fn (m : field_extension_with_base_equiv k F k' E) (f : E) : F :=
  letI := m.φ.toAlgebra
  Algebra.norm F f

end

end valuation_derivation_degree.V

end
