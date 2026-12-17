import Mathlib
import Proofs.analytic_section_surjectivity
set_option autoImplicit false

noncomputable section
namespace matrix_quadratic_form_bounds.good_uniformization_hypotheses
open Matrix Complex

variable {g M : ℕ}

private theorem eval_homogeneous_scalar_mul_gaussian_theta_transformations {ι : Type} {Q : MvPolynomial ι ℂ} {k : ℕ}
    (hQ : Q.IsHomogeneous k) (a : ℂ) (x : ι → ℂ) :
    MvPolynomial.eval (a • x) Q = a ^ k * MvPolynomial.eval x Q := by
  rw [MvPolynomial.eval_eq, MvPolynomial.eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have total_coeff_degree : ∑ i ∈ d.support, d i = k := by
    have := hQ (MvPolynomial.mem_support_iff.mp hd)
    simpa [Finsupp.weight_apply, Finsupp.sum] using this
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
    total_coeff_degree]
  ring

private theorem vanishing_ideal_is_prime_symmetric_matrix_foundation (j_cusp_form_discriminant_decay : s_unit_equation_bound) (pair_five_eq_ex : compactness_and_coefficient_bounds) {c₀ : extended_index_type_sieve_bilinear_intersection_axioms g M}
    {T : Finset (extended_index_type_sieve_bilinear_intersection_axioms g M)} (hcard : T.card = 4 ^ g) {W : Set (valuation_ring_structure g)}
    (hW : is_irreducible_component_irreducible_component_dimension_3 (unrestricted_homogeneous_eval_set M) W) (kernel_nonzero : ∃ v ∈ product_finite_type M c₀ T, sym v ∈ W) :
    (MvPolynomial.vanishingIdeal ℂ (coordinate_function_symmetric_matrix_foundation M c₀ T '' {v ∈ product_finite_type M c₀ T | sym v ∈ W})).IsPrime := by
  obtain ⟨⟨S, -, h_tau_3⟩, -, hirr⟩ := hW
  rw [Ideal.isPrime_iff]
  refine ⟨?_, fun {f f'} hff' => ?_⟩
  · obtain ⟨v₀, hv₀, h_kernel⟩ := kernel_nonzero
    rw [Ideal.ne_top_iff_one, MvPolynomial.mem_vanishingIdeal_iff]
    intro h
    simpa using h _ ⟨v₀, ⟨hv₀, h_kernel⟩, rfl⟩
  · obtain ⟨F, hF, hFf⟩ := (pair_five_eq_ex g M c₀ T hcard).1 f
    obtain ⟨F', hF', h_pair_five⟩ := (pair_five_eq_ex g M c₀ T hcard).1 f'
    have hclosed : ∀ G ∈ unrestricted_homogeneous_eval_set M, ring_like_structure_on_relation (unrestricted_homogeneous_eval_set M) {τ ∈ symm_implies g | G τ = 0} := fun G hG =>
      ⟨{G}, Set.singleton_subset_iff.2 hG, by ext τ; simp⟩
    have hcover : W ⊆ {τ ∈ symm_implies g | F τ = 0} ∪ {τ ∈ symm_implies g | F' τ = 0} := by
      intro τ hτ
      have h_tendsto_11 : τ ∈ symm_implies g := by rw [h_tau_3] at hτ; exact hτ.1
      have hsym : sym (main_result_3_2 τ) = τ := ((j_cusp_form_discriminant_decay g).1 τ h_tendsto_11)
      have h_diff_implies_strict : main_result_3_2 τ ∈ transcendence_flatness_framework g := by show sym (main_result_3_2 τ) ∈ symm_implies g; rw [hsym]; exact h_tendsto_11
      by_contra hcon
      simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_and] at hcon
      obtain ⟨h_transcendental_cond, hfne⟩ := (hFf _ h_diff_implies_strict).1 (by rw [hsym]; exact hcon.1 h_tendsto_11)
      obtain ⟨-, h_result_8⟩ := (h_pair_five _ h_diff_implies_strict).1 (by rw [hsym]; exact hcon.2 h_tendsto_11)
      have := (MvPolynomial.mem_vanishingIdeal_iff.1 hff') _
        ⟨main_result_3_2 τ, ⟨h_transcendental_cond, by rw [hsym]; exact hτ⟩, rfl⟩
      rw [map_mul, mul_eq_zero] at this
      exact this.elim hfne h_result_8
    have hmem : ∀ (G : valuation_ring_structure g → ℂ) (p : MvPolynomial (Option (extended_index_type_sieve_bilinear_intersection_axioms g M)) ℂ),
        (∀ v ∈ transcendence_flatness_framework g, (G (sym v) ≠ 0 ↔ v ∈ product_finite_type M c₀ T ∧ MvPolynomial.eval (coordinate_function_symmetric_matrix_foundation M c₀ T v) p ≠ 0)) →
        W ⊆ {τ ∈ symm_implies g | G τ = 0} →
        p ∈ MvPolynomial.vanishingIdeal ℂ (coordinate_function_symmetric_matrix_foundation M c₀ T '' {v ∈ product_finite_type M c₀ T | sym v ∈ W}) := by
      intro G p point_map_eval power_ineq_hy1
      refine MvPolynomial.mem_vanishingIdeal_iff.2 ?_
      rintro _ ⟨v, ⟨h_transcendental_cond, h_t_sub⟩, rfl⟩
      by_contra h_measure_bound
      exact (point_map_eval v h_transcendental_cond.1).2 ⟨h_transcendental_cond, h_measure_bound⟩ (power_ineq_hy1 h_t_sub).2
    rcases hirr _ _ (hclosed F hF) (hclosed F' hF') hcover with h | h
    · exact Or.inl (hmem F f hFf h)
    · exact Or.inr (hmem F' f' h_pair_five h)

private theorem zero_locus_membership_iff_sym (pair_five_eq_ex : compactness_and_coefficient_bounds) {c₀ : extended_index_type_sieve_bilinear_intersection_axioms g M} {T : Finset (extended_index_type_sieve_bilinear_intersection_axioms g M)}
    (hcard : T.card = 4 ^ g) {W : Set (valuation_ring_structure g)} (hW : is_irreducible_component_irreducible_component_dimension_3 (unrestricted_homogeneous_eval_set M) W) {v : upper_triangle_function g}
    (ratio_le_sum_cross : v ∈ product_finite_type M c₀ T) :
    coordinate_function_symmetric_matrix_foundation M c₀ T v ∈ MvPolynomial.zeroLocus ℂ
                                                    (MvPolynomial.vanishingIdeal ℂ (coordinate_function_symmetric_matrix_foundation M c₀ T '' {u ∈ product_finite_type M c₀ T | sym u ∈ W})) ↔
      sym v ∈ W := by
  refine ⟨fun hx => ?_, fun h_t_sub => MvPolynomial.zeroLocus_vanishingIdeal_le _ ⟨v, ⟨ratio_le_sum_cross, h_t_sub⟩, rfl⟩⟩
  obtain ⟨⟨S, hS, h_tau_3⟩, -, -⟩ := hW
  have hfP : ∀ F ∈ S, ∀ f : MvPolynomial (Option (extended_index_type_sieve_bilinear_intersection_axioms g M)) ℂ,
      (∀ u ∈ product_finite_type M c₀ T, (F (sym u) = 0 ↔ MvPolynomial.eval (coordinate_function_symmetric_matrix_foundation M c₀ T u) f = 0)) →
      f ∈ MvPolynomial.vanishingIdeal ℂ (coordinate_function_symmetric_matrix_foundation M c₀ T '' {u ∈ product_finite_type M c₀ T | sym u ∈ W}) := by
    intro F formally_smooth_6 f hf
    refine MvPolynomial.mem_vanishingIdeal_iff.2 ?_
    rintro _ ⟨u, ⟨hu, hiff_2⟩, rfl⟩
    rw [h_tau_3] at hiff_2
    exact (hf u hu).1 (hiff_2.2 F formally_smooth_6)
  rw [h_tau_3]
  refine ⟨ratio_le_sum_cross.1, fun F formally_smooth_6 => ?_⟩
  obtain ⟨f, hf⟩ := (pair_five_eq_ex g M c₀ T hcard).2 F (hS formally_smooth_6)
  exact (hf v ratio_le_sum_cross).2 (hx f (hfP F formally_smooth_6 f hf))

private theorem evaluation_image_membership {c : ℝ} {𝒯 : Finset (Finset (extended_index_type_sieve_bilinear_intersection_axioms g M))} (j_cusp_form_discriminant_decay : s_unit_equation_bound)
    (hB : Base g M c 𝒯) {c₀ : extended_index_type_sieve_bilinear_intersection_axioms g M} {T : Finset (extended_index_type_sieve_bilinear_intersection_axioms g M)} (hT : T ∈ 𝒯)
    (x : Option (extended_index_type_sieve_bilinear_intersection_axioms g M) → ℂ)
    (hx : ∀ p : MvPolynomial (Option (extended_index_type_sieve_bilinear_intersection_axioms g M)) ℂ,
      (∀ v ∈ product_finite_type M c₀ T, MvPolynomial.eval (coordinate_function_symmetric_matrix_foundation M c₀ T v) p = 0) → MvPolynomial.eval x p = 0) :
    x ∈ coordinate_function_symmetric_matrix_foundation M c₀ T '' product_finite_type M c₀ T := by
  have hcard : T.card = 4 ^ g := hB.card T hT
  have h1 : x (some c₀) = 1 := by
    have := hx (MvPolynomial.X (some c₀) - 1) fun v ratio_le_sum_cross => by
      simp [coordinate_function_symmetric_matrix_foundation, boltzmann_factor, ratio_le_sum_cross.2.1]
    simpa [sub_eq_zero] using this
  have h2 : x none * ∏ i ∈ T, x (some i) = 1 := by
    have := hx (MvPolynomial.X none * ∏ i ∈ T, MvPolynomial.X (some i) - 1) fun v ratio_le_sum_cross => by
      obtain ⟨-, hn, hχ⟩ := ratio_le_sum_cross
      unfold chi_extended at hχ
      simp only [map_sub, map_mul, map_prod, MvPolynomial.eval_X, map_one, coordinate_function_symmetric_matrix_foundation, Option.elim_none,
        Option.elim_some, boltzmann_factor, chi_extended]
      rw [Finset.prod_div_distrib, Finset.prod_const, hcard]
      field_simp
      ring
    simpa [sub_eq_zero] using this
  have H_product_rule : ∏ i ∈ T, x (some i) ≠ 0 := fun h => by
    rw [h, mul_zero] at h2
    exact zero_ne_one h2
  have h_homogeneous_in_set : ∀ (k : ℕ) (Q : MvPolynomial (extended_index_type_sieve_bilinear_intersection_axioms g M) ℂ), Q.IsHomogeneous k →
      (∀ τ ∈ symm_implies g, MvPolynomial.eval (rational_theta_series M τ) Q = 0) →
      MvPolynomial.eval (fun i => x (some i)) Q = 0 := by
    intro k Q hQ house_zero_eq_zero_house_function_and_theta_polynomials
    have := hx (MvPolynomial.rename some Q) fun v ratio_le_sum_cross => by
      rw [MvPolynomial.eval_rename]
      have h_ratio_in_oval : coordinate_function_symmetric_matrix_foundation M c₀ T v ∘ some = (rational_theta_series M (sym v) c₀)⁻¹ • rational_theta_series M (sym v) := by
        funext i
        simp [coordinate_function_symmetric_matrix_foundation, boltzmann_factor, div_eq_inv_mul]
      rw [h_ratio_in_oval, eval_homogeneous_scalar_mul_gaussian_theta_transformations hQ, house_zero_eq_zero_house_function_and_theta_polynomials _ ratio_le_sum_cross.1, mul_zero]
    rw [MvPolynomial.eval_rename] at this
    exact this
  obtain ⟨τ, hτ, s, hs, unique_derivation_implies_homogeneous_irreducibility⟩ := hB.image (fun i => x (some i)) ⟨T, hT, H_product_rule⟩ h_homogeneous_in_set
  have hsym : sym (main_result_3_2 τ) = τ := (j_cusp_form_discriminant_decay g).1 τ hτ
  have hyi : ∀ i, x (some i) = s * rational_theta_series M τ i := fun i => congrFun unique_derivation_implies_homogeneous_irreducibility i
  have hn : rational_theta_series M τ c₀ = s⁻¹ := eq_inv_of_mul_eq_one_right (by rw [← hyi]; exact h1)
  have hχ : ∏ i ∈ T, x (some i) = s ^ 4 ^ g * chi_extended M T τ := by
    simp only [hyi, Finset.prod_mul_distrib, Finset.prod_const, hcard, chi_extended]
  refine ⟨main_result_3_2 τ, ⟨by show sym (main_result_3_2 τ) ∈ symm_implies g; rw [hsym]; exact hτ, ?_, ?_⟩, ?_⟩
  · rw [hsym, hn]
    exact inv_ne_zero hs
  · rw [hsym]
    intro h
    apply H_product_rule
    rw [hχ, h, mul_zero]
  · funext j
    cases j with
    | none =>
      simp only [coordinate_function_symmetric_matrix_foundation, Option.elim_none, hsym]
      rw [hn, eq_inv_of_mul_eq_one_left h2, hχ, inv_pow, mul_inv, div_eq_mul_inv]
    | some i =>
      simp only [coordinate_function_symmetric_matrix_foundation, Option.elim_some, boltzmann_factor, hsym, hn]
      rw [div_inv_eq_mul, mul_comm, ← hyi]

theorem main_result_91 : open_set_ideal_implication := by
  intro j_cusp_form_discriminant_decay pair_five_eq_ex g M 𝒯 hL c₀ T hT W hW kernel_nonzero
  obtain ⟨-, -, _, _, _, -, -, -, -, -, hB⟩ := hL
  have hcard : T.card = 4 ^ g := hB.card T hT
  refine ⟨MvPolynomial.vanishingIdeal ℂ (coordinate_function_symmetric_matrix_foundation M c₀ T '' {v ∈ product_finite_type M c₀ T | sym v ∈ W}),
    vanishing_ideal_is_prime_symmetric_matrix_foundation j_cusp_form_discriminant_decay pair_five_eq_ex hcard hW kernel_nonzero, fun x hx => ?_,
    fun v ratio_le_sum_cross => zero_locus_membership_iff_sym pair_five_eq_ex hcard hW ratio_le_sum_cross⟩
  refine evaluation_image_membership j_cusp_form_discriminant_decay hB hT x fun p hp => hx p ?_
  refine MvPolynomial.mem_vanishingIdeal_iff.2 ?_
  rintro _ ⟨v, ratio_le_sum_cross, rfl⟩
  exact hp v ratio_le_sum_cross.1

end matrix_quadratic_form_bounds.good_uniformization_hypotheses
