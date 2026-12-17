module
public import Proofs.valuation_polynomial_integral_bound
public import Proofs.algebraic_independence_valuation_2

@[expose] public section

noncomputable section

namespace bounded_height_framework.linear_recurrence_and_polynomial_bounds

open valuation_derivation_degree.V char_p_frobenius_coefficients IntermediateField Module Polynomial

namespace extension_data_valuation_ring_integral_closure

variable {k L index_degree sum_type_with_bool_pair : Type} [Field k] [Field L] [Algebra k L] [Field index_degree] [Field sum_type_with_bool_pair] [Algebra index_degree sum_type_with_bool_pair]
  {R : extension_data_valuation_ring_integral_closure k L index_degree sum_type_with_bool_pair}
variable [IsAlgClosed k] [transcendental_extension_class_valuation_derivation_degree k L] [IsAlgClosed index_degree] [transcendental_extension_class_valuation_derivation_degree index_degree sum_type_with_bool_pair]

variable {t : L}

omit [IsAlgClosed k] [transcendental_extension_class_valuation_derivation_degree k L] [IsAlgClosed index_degree] [transcendental_extension_class_valuation_derivation_degree index_degree sum_type_with_bool_pair] in
private theorem transcendental_implies_nonzero_heights_valuations_kahler {K E : Type} [Field K] [Field E] [Algebra K E] {x : E}
    (hx : Transcendental K x) : x ≠ 0 := fun h => hx (h ▸ isAlgebraic_zero)

theorem transcendental_reduction_element.inverse_degree_preserved (ht : R.transcendental_reduction_element t) :
    (monomial_weight index_degree (R.reduce_element t))⁻.degree = (monomial_weight k t)⁻.degree := by
  rw [transcendental_negative_degree ht.transcendental, transcendental_negative_degree (transcendental_over_base_field ht.transcendental), ht.finrank_eq]

theorem transcendental_reduction_element.valuation_module_membership_transfer (ht : R.transcendental_reduction_element t) {m : ℕ} {f : L}
    (hf : f ∈ bounded_element_submodule (m • (monomial_weight k t)⁻)) : R.reduce_element f ∈ bounded_element_submodule (m • (monomial_weight index_degree (R.reduce_element t))⁻) := by
  have height_of_finite_family_nonneg : t ≠ 0 := transcendental_implies_nonzero_heights_valuations_kahler (transcendental_over_base_field ht.transcendental)
  have h_t_pow_nonneg : R.reduce_element t ≠ 0 := transcendental_implies_nonzero_heights_valuations_kahler ht.transcendental
  by_cases hW : f ∈ R.W
  swap
  · rw [coeff_of_not_mem_support hW]
    exact (bounded_element_submodule _).zero_mem
  rw [rr_space_membership_characterization height_of_finite_family_nonneg] at hf
  rw [rr_space_membership_characterization h_t_pow_nonneg]
  refine ⟨ht.ring_hom_preserves_membership hf.1, ?_⟩
  have h2 := ht.inv_2.ring_hom_preserves_membership hf.2
  rwa [coeff_mul_2 hW (pow_mem ht.inv_2.mem m), coeff_pow_x, valuation_of_inverse_derivation_preserves_valuation_lt_one_group] at h2

theorem transcendental_reduction_element.transcendence_degree_le (ht : R.transcendental_reduction_element t) : genus_2 index_degree sum_type_with_bool_pair ≤ genus_2 k L := by
  have quadratic_form_real_part_nonnegativity : 0 < (monomial_weight k t)⁻.degree := transcendental_valuation_degree_positive (transcendental_over_base_field ht.transcendental)
  set m : ℕ := 2 * (genus_2 k L + genus_2 index_degree sum_type_with_bool_pair) with hm
  have hmn : (m : ℤ) ≤ m * (monomial_weight k t)⁻.degree := le_mul_of_one_le_right (by positivity) quadratic_form_real_part_nonnegativity
  have hd : (m • (monomial_weight k t)⁻).degree = m * (monomial_weight k t)⁻.degree := by rw [map_nsmul, nsmul_eq_mul]
  have hdb : (m • (monomial_weight index_degree (R.reduce_element t))⁻).degree = m * (monomial_weight k t)⁻.degree := by
    rw [map_nsmul, nsmul_eq_mul, ht.inverse_degree_preserved]
  have hg0 : (0 : ℤ) ≤ genus_2 index_degree sum_type_with_bool_pair := Nat.cast_nonneg _
  have hg1 : (0 : ℤ) ≤ genus_2 k L := Nat.cast_nonneg _
  have unitary_inverse_product : (m : ℤ) = 2 * ((genus_2 k L : ℤ) + genus_2 index_degree sum_type_with_bool_pair) := by rw [hm]; push_cast; ring
  have e := degree_plus_one_identity (D := m • (monomial_weight k t)⁻) (by rw [hd]; linarith)
  have matrix_dim := degree_plus_one_identity (D := m • (monomial_weight index_degree (R.reduce_element t))⁻) (by rw [hdb]; linarith)
  have hle : bounded_dimension (m • (monomial_weight k t)⁻) ≤ bounded_dimension (m • (monomial_weight index_degree (R.reduce_element t))⁻) :=
    ht.scalar_extension_rank_inequality fun _ hf => ht.valuation_module_membership_transfer hf
  have hle' : (bounded_dimension (m • (monomial_weight k t)⁻) : ℤ) ≤ bounded_dimension (m • (monomial_weight index_degree (R.reduce_element t))⁻) := by exact_mod_cast hle
  rw [hd] at e
  rw [hdb] at matrix_dim
  have : (genus_2 index_degree sum_type_with_bool_pair : ℤ) ≤ genus_2 k L := by linarith
  exact_mod_cast this

theorem transcendental_reduction_element.eventual_module_surjectivity (ht : R.transcendental_reduction_element t) (hg : genus_2 k L = genus_2 index_degree sum_type_with_bool_pair) :
    ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ b ∈ bounded_element_submodule (m • (monomial_weight index_degree (R.reduce_element t))⁻),
      ∃ f ∈ bounded_element_submodule (m • (monomial_weight k t)⁻), f ∈ R.W ∧ R.reduce_element f = b := by
  have quadratic_form_real_part_nonnegativity : 0 < (monomial_weight k t)⁻.degree := transcendental_valuation_degree_positive (transcendental_over_base_field ht.transcendental)
  refine ⟨2 * genus_2 k L, fun m hm b hb => ?_⟩
  have hm' : ((2 * genus_2 k L : ℕ) : ℤ) ≤ m := by exact_mod_cast hm
  have hmn : (m : ℤ) ≤ m * (monomial_weight k t)⁻.degree := le_mul_of_one_le_right (by positivity) quadratic_form_real_part_nonnegativity
  have hd : (m • (monomial_weight k t)⁻).degree = m * (monomial_weight k t)⁻.degree := by rw [map_nsmul, nsmul_eq_mul]
  have hdb : (m • (monomial_weight index_degree (R.reduce_element t))⁻).degree = m * (monomial_weight k t)⁻.degree := by
    rw [map_nsmul, nsmul_eq_mul, ht.inverse_degree_preserved]
  push_cast at hm'
  have e := degree_plus_one_identity (D := m • (monomial_weight k t)⁻) (by rw [hd]; linarith)
  have matrix_dim := degree_plus_one_identity (D := m • (monomial_weight index_degree (R.reduce_element t))⁻) (by rw [hdb, ← hg]; linarith)
  rw [hd] at e
  rw [hdb, ← hg] at matrix_dim
  have hle : (bounded_dimension (m • (monomial_weight index_degree (R.reduce_element t))⁻) : ℤ) ≤ bounded_dimension (m • (monomial_weight k t)⁻) := by linarith
  have hres := ht.scalar_extension_rank_equality_implies_surjectivity (E := bounded_element_submodule (m • (monomial_weight k t)⁻)) (E' := bounded_element_submodule (m • (monomial_weight index_degree (R.reduce_element t))⁻))
    (fun _ hf => ht.valuation_module_membership_transfer hf) (by exact_mod_cast hle)
  rw [← hres, image_submodule_iff] at hb
  exact hb

theorem transcendental_reduction_element.integral_closure_element_lifting (ht : R.transcendental_reduction_element t) (hg : genus_2 k L = genus_2 index_degree sum_type_with_bool_pair) {b : sum_type_with_bool_pair}
    (hb : b ∈ bounded_lift_subalgebra index_degree (R.reduce_element t)) : ∃ f ∈ bounded_lift_subalgebra k t, f ∈ R.W ∧ R.reduce_element f = b := by
  have height_of_finite_family_nonneg : t ≠ 0 := transcendental_implies_nonzero_heights_valuations_kahler (transcendental_over_base_field ht.transcendental)
  obtain ⟨m₀, hm₀⟩ := ht.eventual_module_surjectivity hg
  obtain ⟨m₁, hm₁⟩ := unit_ball_as_eventual_rr_space.mp hb
  obtain ⟨f, hf, h_orthogonal_5, hfb⟩ := hm₀ (max m₀ m₁) (le_max_left _ _) b (hm₁ _ (le_max_right _ _))
  exact ⟨f, ((rr_space_membership_characterization height_of_finite_family_nonneg _).mp hf).1, h_orthogonal_5, hfb⟩

end extension_data_valuation_ring_integral_closure

end bounded_height_framework.linear_recurrence_and_polynomial_bounds
