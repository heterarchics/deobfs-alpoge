module
public import Proofs.stalk_definedness_generic_point
public import Proofs.valuation_wronskian_properties

@[expose] public section

noncomputable section
namespace bounded_height_framework.distance_completeness.transcendence_basis_filtration_degree
open bounded_height_framework.distance_completeness bounded_height_framework.distance_completeness.proper_integral_group_object_etale_derivations_galois_spectrum bounded_height_framework.V Module

variable {k : Type} [Field k] {V : proper_integral_group_object_etale_derivations_galois_spectrum k}

variable (A : V.divisor_data)

theorem degree_zero_element_transcendence_basis_filtration_degree (m : ℕ) : A.periodic_function_structure m 0 := fun x => by
  rw [zero_mul]
  exact (stalk_image_subring x).zero_mem

theorem degree_add_closed {m : ℕ} {f g : V.K} (hf : A.periodic_function_structure m f) (hg : A.periodic_function_structure m g) : A.periodic_function_structure m (f + g) := fun x => by
  rw [add_mul]
  exact (stalk_image_subring x).add_mem (hf x) (hg x)

theorem degree_smul_closed {m : ℕ} (c : k) {f : V.K} (hf : A.periodic_function_structure m f) : A.periodic_function_structure m (c • f) := fun x => by
  rw [Algebra.smul_def, mul_assoc]
  exact (stalk_image_subring x).mul_mem (valuation_on_constants x c) (hf x)

theorem degree_mul_closed {m m' : ℕ} {f g : V.K} (hf : A.periodic_function_structure m f) (hg : A.periodic_function_structure m' g) :
    A.periodic_function_structure (m + m') (f * g) := fun x => by
  rw [pow_add, mul_mul_mul_comm]
  exact (stalk_image_subring x).mul_mem (hf x) (hg x)

def degree_submodule (m : ℕ) : Submodule k V.K where
  carrier := {f | A.periodic_function_structure m f}
  add_mem' := degree_add_closed A
  zero_mem' := degree_zero_element_transcendence_basis_filtration_degree A m
  smul_mem' c _ hf := degree_smul_closed A c hf

theorem degree_submodule_is_span (m : ℕ) : Submodule.span k {f | A.periodic_function_structure m f} = degree_submodule A m :=
  Submodule.span_eq (degree_submodule A m)

theorem nondegenerate_exists_positive_degree (hA : A.polynomial_growth_condition_kahler_form_growth_conditions) : ∃ m, 0 < m ∧ ∃ f, f ≠ 0 ∧ A.periodic_function_structure m f := by
  obtain ⟨c, hc, delta_neighborhood⟩ := hA
  obtain ⟨m, hm, hm1⟩ := (delta_neighborhood.and_eventually (Filter.eventually_ge_atTop 1)).exists
  have house_pow_le_pow_house : (1 : ℝ) ≤ (m : ℝ) ^ V.dim := one_le_pow₀ (by exact_mod_cast hm1)
  have hpos : (0 : ℝ) < finrank k (Submodule.span k {f | A.periodic_function_structure m f}) :=
    lt_of_lt_of_le (mul_pos hc (lt_of_lt_of_le one_pos house_pow_le_pow_house)) hm
  rw [degree_submodule_is_span] at hpos
  have kernel_nonzero : degree_submodule A m ≠ ⊥ := fun h => by
    rw [h, finrank_bot, Nat.cast_zero] at hpos
    exact lt_irrefl _ hpos
  obtain ⟨f, hf, rational_in_zmultiples_implies_zero⟩ := Submodule.exists_mem_ne_zero_of_ne_bot kernel_nonzero
  exact ⟨m, hm1, f, rational_in_zmultiples_implies_zero, hf⟩

def fraction_field_of_filtration : IntermediateField k V.K :=
  IntermediateField.adjoin k {f | ∃ m, 0 < m ∧ ∃ s s', A.periodic_function_structure m s ∧ A.periodic_function_structure m s' ∧ s' ≠ 0 ∧ f = s / s'}

theorem quotient_in_fraction_field {m : ℕ} (hm : 0 < m) {s s' : V.K} (hs : A.periodic_function_structure m s) (hs' : A.periodic_function_structure m s')
    (h0 : s' ≠ 0) : s / s' ∈ fraction_field_of_filtration A :=
  IntermediateField.subset_adjoin _ _ ⟨m, hm, s, s', hs, hs', h0, rfl⟩

end bounded_height_framework.distance_completeness.transcendence_basis_filtration_degree
