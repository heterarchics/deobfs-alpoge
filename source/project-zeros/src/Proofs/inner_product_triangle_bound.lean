module

public import Proofs.sieve_pairing_modular_lift

@[expose] public section

noncomputable section

namespace spectral_character_approximation.global_zeta_properties.inner_product_triangle_bound

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.normed_smul_metric_space

theorem triangle_inequality_bound_inner_product_triangle_bound (w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve) {x x' : w.A.M.F} {R R' B B' e e' δ S K ε b : ℝ}
    (hx : w.approximation_sequence x R B e) (hx' : w.approximation_sequence x' R' B' e') (hδ : 0 < δ) (hS : R + 2 * δ ≤ S)
    (hS' : R' + 2 * δ ≤ S) (hK : 0 < K) (ω : prime_weight_structure)
    (h : ω.weight_exception_sum_bound ε fun P => b ≤ inner_product_form (w.A.field_map P x) (w.A.field_map P x')) (epsilon_minus_one_mem : ε < 1)
    (hε : ε + (B + B' + 2000 * S * (2 * S / δ)) / (K * ω.Λ) < 1) :
    b - ((norm_from_origin x + norm_from_origin x') * (2 * (e + e' + 4 * δ) + √(8 * S * K)) +
      (2 * (e + e' + 4 * δ) + √(8 * S * K)) ^ 2 / 2) ≤ inner_product_form x x' := by
  have he : 0 ≤ e := by obtain ⟨y, -, hy⟩ := hx; exact dist_nonneg.trans hy
  have coroot_commutes_with_other_e : 0 ≤ e' := by obtain ⟨y, -, hy⟩ := hx'; exact dist_nonneg.trans hy
  have hn := norm_nonneg_normed_cone_structure_3 x
  have hn' := norm_nonneg_normed_cone_structure_3 x'
  set A := norm_from_origin x ^ 2 + norm_from_origin x' ^ 2 with hA
  obtain ⟨P, -, hP⟩ := prime_weight_structure.weight_exception_sum_bound.exists ω h epsilon_minus_one_mem
  have bound_le_t : 2 * b ≤ A := by
    have h1 := le_abs_self (inner_product_form (w.A.field_map P x) (w.A.field_map P x'))
    have h2 := inner_le_norm_mul_norm_normed_cone_structure_3 (w.A.field_map P x) (w.A.field_map P x')
    rw [matroid_structure_entropy_decomposition_determinant_3.map_preserves_lattice_configuration_box_element_4, matroid_structure_entropy_decomposition_determinant_3.map_preserves_lattice_configuration_box_element_4] at h2
    nlinarith [sq_nonneg (norm_from_origin x - norm_from_origin x')]
  set η := min (√(A - 2 * b)) (norm_from_origin x + norm_from_origin x') with hη
  have h_cc_nonzero : 0 ≤ η := le_min (Real.sqrt_nonneg _) (by linarith)
  have sq_nonneg_dist : η ^ 2 ≤ A - 2 * b := by
    have h1 : η ≤ √(A - 2 * b) := min_le_left _ _
    have h2 := pow_le_pow_left₀ h_cc_nonzero h1 2
    rwa [Real.sq_sqrt (by linarith)] at h2
  have h_bound_117 : η ≤ norm_from_origin x + norm_from_origin x' := min_le_right _ _
  have h_main_bound_3 : ω.weight_exception_sum_bound ε fun P => dist (w.A.field_map P x) (w.A.field_map P x') ≤ η := by
    refine prime_weight_structure.weight_exception_sum_bound.mono ω h le_rfl ?_
    intro Q _ hQ
    refine le_min ?_ ?_
    · apply Real.le_sqrt_of_sq_le
      rw [dist_sq_expansion_normed_cone_structure, matroid_structure_entropy_decomposition_determinant_3.map_preserves_lattice_configuration_box_element_4, matroid_structure_entropy_decomposition_determinant_3.map_preserves_lattice_configuration_box_element_4]
      linarith
    · have := dist_triangle (w.A.field_map Q x) 0 (w.A.field_map Q x')
      have e1 : dist (w.A.field_map Q x) 0 = norm_from_origin x := by
        rw [← matroid_structure_entropy_decomposition_determinant_3.map_preserves_lattice_configuration_box_element_4 Q x]; rfl
      have e2 : dist 0 (w.A.field_map Q x') = norm_from_origin x' := by
        rw [dist_comm, ← matroid_structure_entropy_decomposition_determinant_3.map_preserves_lattice_configuration_box_element_4 Q x']; rfl
      linarith
  have hd := w.dist_bound_via_covering hx hx' hδ hS hS' hK ω h_main_bound_3 hε
  set schwarz_lemma_monotonicity := 2 * (e + e' + 4 * δ) + √(8 * S * K) with h_e_eq_zero
  have h_degree_le : 0 ≤ schwarz_lemma_monotonicity := by have := Real.sqrt_nonneg (8 * S * K); linarith
  have moller_character_formula := dist_nonneg (x := x) (y := x')
  have hd' : dist x x' ≤ η + schwarz_lemma_monotonicity := by rw [h_e_eq_zero]; linarith [hd]
  have h_sq_le_mq_bound : dist x x' ^ 2 ≤ (η + schwarz_lemma_monotonicity) ^ 2 := pow_le_pow_left₀ moller_character_formula hd' 2
  have hip : dist x x' ^ 2 = A - 2 * inner_product_form x x' := by rw [dist_sq_expansion_normed_cone_structure]
  have h_shift_degree_eq : η * schwarz_lemma_monotonicity ≤ (norm_from_origin x + norm_from_origin x') * schwarz_lemma_monotonicity := mul_le_mul_of_nonneg_right h_bound_117 h_degree_le
  nlinarith

end spectral_character_approximation.global_zeta_properties.inner_product_triangle_bound
