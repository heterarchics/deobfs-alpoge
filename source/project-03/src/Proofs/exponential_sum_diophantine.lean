import Proofs.conjugate_approximation
import Proofs.computability_lemmas
import Proofs.algebraic_height_bounds_4

noncomputable section

namespace bounded_height_framework.diophantine_approximation_bounds_2.matrix_rank_height_property

open bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions Polynomial

private theorem exp_le_three_pow_exponential_and_computability_lemmas (N : ℕ) : Real.exp N ≤ (3 : ℝ) ^ N := by
  rw [← Real.exp_one_pow]
  have h1 := Real.exp_one_lt_d9
  exact pow_le_pow_left₀ (Real.exp_pos 1).le (by norm_num at h1 ⊢; linarith) N

theorem exponential_sum_injectivity (h_ae_linear : nonvanishing_determinant_condition) {s t : ℕ} {β : Fin s → ℂ}
    {Q : Fin s → ℂ[X]} {β' : Fin t → ℂ} {Q' : Fin t → ℂ[X]} (hβ : Function.Injective β)
    (beta_ne_zero : ∀ i, β i ≠ 0) (hQ : ∀ i, Q i ≠ 0) (hβ' : Function.Injective β')
    (beta_nonneg : ∀ j, β' j ≠ 0) (hsum : ∀ m, weighted_polynomial_eval_sum β Q m = weighted_polynomial_eval_sum β' Q' m) (i : Fin s) :
    ∃ j, β' j = β i ∧ Q' j = Q i := by
  classical
  set S : Finset ℂ := Finset.univ.image β ∪ Finset.univ.image β' with hS
  have h_free_lattice_eval : ∀ i', β i' ∈ S := fun i' =>
    Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))
  have beta_prime_in_s : ∀ j, β' j ∈ S := fun j =>
    Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))
  obtain ⟨P, hP⟩ : ∃ P : ℂ → ℂ[X], P = fun b =>
      (∑ i' ∈ Finset.univ.filter (fun i' => β i' = b), Q i') -
        ∑ j ∈ Finset.univ.filter (fun j => β' j = b), Q' j := ⟨_, rfl⟩
  obtain ⟨γ, hγ⟩ : ∃ γ : Fin S.card → ℂ, γ = fun a => ((S.equivFin.symm a : S) : ℂ) := ⟨_, rfl⟩
  have h_injective_10 : Function.Injective γ := fun a b h =>
    S.equivFin.symm.injective (Subtype.ext (by rw [hγ] at h; exact h))
  have h_diag_bound : ∀ a, γ a ≠ 0 := by
    intro a
    have hmem : γ a ∈ S := by rw [hγ]; exact (S.equivFin.symm a).2
    rw [hS, Finset.mem_union, Finset.mem_image, Finset.mem_image] at hmem
    rcases hmem with ⟨i', _, hi'⟩ | ⟨j, _, hj⟩
    · rw [← hi']; exact beta_ne_zero i'
    · rw [← hj]; exact beta_nonneg j
  have last_component_2 : ∀ {u : ℕ} (b' : Fin u → ℂ) (R' : Fin u → ℂ[X]), (∀ j, b' j ∈ S) → ∀ m : ℕ,
      ∑ b ∈ S, (∑ j ∈ Finset.univ.filter (fun j => b' j = b), R' j).eval (m : ℂ) * b ^ m =
        weighted_polynomial_eval_sum b' R' m := by
    intro u b' R' hb' m
    rw [weighted_polynomial_eval_sum, ← Finset.sum_fiberwise_of_maps_to (g := b') (t := S) (fun j _ => hb' j)
      (fun j => (R' j).eval (m : ℂ) * b' j ^ m)]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Polynomial.eval_finset_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [(Finset.mem_filter.1 hj).2]
  have hP0 : ∀ m : ℕ, weighted_polynomial_eval_sum γ (fun a => P (γ a)) m = 0 := by
    intro m
    have h1 : weighted_polynomial_eval_sum γ (fun a => P (γ a)) m = ∑ b ∈ S, (P b).eval (m : ℂ) * b ^ m := by
      rw [weighted_polynomial_eval_sum, hγ]
      exact (Equiv.sum_comp S.equivFin.symm
        (fun x : S => (P x).eval (m : ℂ) * (x : ℂ) ^ m)).trans
        (Finset.sum_coe_sort S (fun b => (P b).eval (m : ℂ) * b ^ m))
    rw [h1, hP]
    simp only [Polynomial.eval_sub, sub_mul, Finset.sum_sub_distrib]
    rw [last_component_2 β Q h_free_lattice_eval m, last_component_2 β' Q' beta_prime_in_s m, hsum m, sub_self]
  have hz := h_ae_linear S.card γ (fun a => P (γ a)) h_injective_10 h_diag_bound hP0
  have hPi : P (β i) = 0 := by
    have h1 := hz (S.equivFin ⟨β i, h_free_lattice_eval i⟩)
    rw [hγ] at h1
    simpa only [Equiv.symm_apply_apply] using h1
  have hQi : ∑ i' ∈ Finset.univ.filter (fun i' => β i' = β i), Q i' = Q i := by
    rw [Finset.sum_eq_single i]
    · intro i' hi' kernel_nonzero
      exact absurd (hβ (Finset.mem_filter.1 hi').2) kernel_nonzero
    · intro hi
      exact absurd (by simp : i ∈ Finset.univ.filter fun i' => β i' = β i) hi
  have heq : ∑ j ∈ Finset.univ.filter (fun j => β' j = β i), Q' j = Q i := by
    have h1 := hPi
    rw [hP] at h1
    simp only at h1
    rw [hQi, sub_eq_zero] at h1
    exact h1.symm
  by_cases hex : ∃ j, β' j = β i
  · obtain ⟨j, hj⟩ := hex
    refine ⟨j, hj, ?_⟩
    rw [← heq, Finset.sum_eq_single j]
    · intro j' hj' kernel_nonzero
      exact absurd (hβ' ((Finset.mem_filter.1 hj').2.trans hj.symm)) kernel_nonzero
    · intro hj'
      exact absurd (by simp [hj] : j ∈ Finset.univ.filter fun j' => β' j' = β i) hj'
  · exfalso
    push Not at hex
    rw [Finset.filter_false_of_mem (fun j _ => hex j), Finset.sum_empty] at heq
    exact hQ i heq.symm

theorem b_n_diophantine_property (h_ae_linear : nonvanishing_determinant_condition) (h_roth_theorem : complex_approximation_degree_and_conjugate_bound)
    {B N : ℕ → ℕ → ℕ} (hF : number_field_approximation_with_height_bound_exponential_and_computability_lemmas B) (hS : positive_diagonal_quadratic_form N) :
    bounded_negativity_witness (bounded_max_N_times_sup B N) (bounded_sup_exponential_and_computability_lemmas B) := by
  intro k H a u hu r hr s β Q group_convolution_form neg_dominant_case M hM
  classical
  obtain ⟨K, _, _, σ, τ, total_coeff_degree, hτ, nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat⟩ := hF k H a u hu
  obtain ⟨t, preimage_elem, quadratic_form_axioms, separating_polynomial, hD0, h_param_power_bound, h_bounded_height_5, hQb, h_kahler_gen⟩ := nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat r hr
  obtain ⟨h_factorization_10, -, -⟩ := h_roth_theorem k H a u hu r hr s β Q group_convolution_form
  have h_indexed_bound : ∀ i, ∃ j, σ (preimage_elem j) = β i ∧ C (σ separating_polynomial)⁻¹ * (quadratic_form_axioms j).map σ = Q i := fun i =>
    exponential_sum_injectivity h_ae_linear group_convolution_form.1 group_convolution_form.2.1 group_convolution_form.2.2.1 h_kahler_gen.1 h_kahler_gen.2.1
      (fun m => (group_convolution_form.2.2.2 m).symm.trans (h_kahler_gen.2.2.2 m)) i
  choose f w_choice lin_indep using h_indexed_bound
  have h_coeff_eq_4 : ∀ i j, (Q i).coeff j = σ ((quadratic_form_axioms (f i)).coeff j * separating_polynomial⁻¹) := by
    intro i j
    rw [← lin_indep i, coeff_C_mul, coeff_map, map_mul, map_inv₀]
    ring
  have h_approx_bound_11 : ∀ x : K, bounded_integral_element_height_and_lattice_definitions (B k H) x → log_height_single_element x ≤ B k H := by
    intro x hx
    have hB0 : (0 : ℝ) ≤ B k H := Nat.cast_nonneg _
    have h1 : bounded_integral_element_height_and_lattice_definitions ((B k H : ℝ) + 1) x :=
      ⟨hx.1, fun σ' => (hx.2 σ').trans (by linarith)⟩
    have h2 := log_bound_on_algebraic_elements_main K 1 ((B k H : ℝ) + 1) ![x] (by linarith)
      (fun j => by fin_cases j; exact h1)
    have h3 : log_height_single_element x = height_with_unity_prepended ![x] := rfl
    have h4 := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < B k H + 1)
    rw [h3]
    linarith
  have hmul : ∀ x y : K, log_height_single_element (x * y) ≤ log_height_single_element x + log_height_single_element y :=
    fun x y => (height_subadditivity_from_normalization height_normalization_conjecture_theorem K x y).1
  have hinv : ∀ x : K, log_height_single_element x⁻¹ = log_height_single_element x := fun x => by
    simpa using height_power_multiplicativity_from_normalization height_normalization_conjecture_theorem K x (-1)
  have inner_product_nonneg : ∀ i j, log_height_single_element ((quadratic_form_axioms (f i)).coeff j * separating_polynomial⁻¹) ≤ 2 * (B k H : ℝ) := by
    intro i j
    have h1 := hmul ((quadratic_form_axioms (f i)).coeff j) separating_polynomial⁻¹
    rw [hinv] at h1
    have h2 := h_approx_bound_11 _ (hQb (f i) j)
    have h3 := h_approx_bound_11 _ h_param_power_bound
    linarith
  obtain ⟨h_exists_map_2, h_is_integral_14⟩ : ∃ h_exists_map_2 : Fin s → K, h_exists_map_2 = fun i => preimage_elem (f i) := ⟨_, rfl⟩
  obtain ⟨eK, h_all_e_in_k2⟩ : ∃ eK : Fin s → K,
      eK = fun i => (quadratic_form_axioms (f i)).coeff (max_polynomial_degree β Q) * separating_polynomial⁻¹ := ⟨_, rfl⟩
  have h_sigma_ne_zero : ∀ i, σ (h_exists_map_2 i) = β i := fun i => by rw [h_is_integral_14]; exact w_choice i
  have h_sigma_9 : ∀ i, σ (eK i) = (Q i).coeff (max_polynomial_degree β Q) := fun i => by
    rw [h_all_e_in_k2, h_coeff_eq_4]
  have hlead : ∀ m, leading_coeff_dominant_sum β Q m =
      (restricted_weighted_power_sum (fun i => σ (eK i)) (fun i => σ (h_exists_map_2 i)) (max_abs_char_root β) m).re := by
    intro m
    simp only [leading_coeff_dominant_sum, restricted_weighted_power_sum, dominant_roots_indices, h_sigma_ne_zero, h_sigma_9]
  have hα0 : ∀ i, h_exists_map_2 i ≠ 0 := fun i h0 => group_convolution_form.2.1 i (by rw [← h_sigma_ne_zero i, h0, map_zero])
  have log_height_bound : ∀ i, log_height_single_element (h_exists_map_2 i) ≤ ((2 * B k H : ℕ) : ℝ) := fun i => by
    have h1 := h_approx_bound_11 _ (h_bounded_height_5 (f i))
    have hB0 : (0 : ℝ) ≤ B k H := Nat.cast_nonneg _
    rw [h_is_integral_14]; push_cast; linarith
  have h_approx_main : ∀ i, log_height_single_element (eK i) ≤ ((2 * B k H : ℕ) : ℝ) := fun i => by
    rw [h_all_e_in_k2]; push_cast; exact inner_product_nonneg i _
  have hneg : ∃ m₁, (restricted_weighted_power_sum (fun i => σ (eK i)) (fun i => σ (h_exists_map_2 i))
      (max_abs_char_root β) m₁).re < 0 := by
    obtain ⟨m₁, hm₁⟩ := neg_dominant_case
    exact ⟨m₁, by rw [← hlead]; exact hm₁⟩
  obtain ⟨m, hm1, exponential_inverse_for_level_two, h_support_subset_3⟩ := exists_good_power σ τ hτ s (2 * B k H) h_exists_map_2 eK
    (max_abs_char_root β) hα0 log_height_bound h_approx_main hneg M
  rw [← hlead] at h_support_subset_3
  have hs : s ≤ k := by
    have h1 : ∑ _i : Fin s, 1 ≤ ∑ i, ((Q i).natDegree + 1) :=
      Finset.sum_le_sum fun i _ => Nat.le_add_left 1 _
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at h1
    omega
  have h_div_le : max_polynomial_degree β Q ≤ k := by
    refine Finset.sup_le fun i _ => ?_
    have h1 : (Q i).natDegree + 1 ≤ ∑ i, ((Q i).natDegree + 1) :=
      Finset.single_le_sum (f := fun i => (Q i).natDegree + 1) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ i)
    omega
  have hcard : (dominant_roots_indices β).card ≤ k :=
    (Finset.card_filter_le _ _).trans (by rw [Finset.card_univ, Fintype.card_fin]; exact hs)
  have hs0 : 0 < s := by
    rcases Nat.eq_zero_or_pos s with h0 | h0
    · subst h0
      obtain ⟨m₁, hm₁⟩ := neg_dominant_case
      rw [leading_coeff_dominant_sum, dominant_roots_indices, Finset.univ_eq_empty, Finset.filter_empty,
        Finset.sum_empty, Complex.zero_re] at hm₁
      exact absurd hm₁ (lt_irrefl 0)
    · exact h0
  refine ⟨m, hm1, ?_, ?_⟩
  · refine lt_of_lt_of_le exponential_inverse_for_level_two (Nat.add_le_add_left ?_ M)
    unfold bounded_sup_exponential_and_computability_lemmas
    exact le_trans (Finset.le_sup (f := fun d => step_size_bound_exponential_and_computability_lemmas s d (2 * B k H))
      (Finset.mem_range.2 (Nat.lt_succ_of_le total_coeff_degree)))
      (Finset.le_sup (f := fun n => (Finset.range (k.factorial + 1)).sup fun d =>
        step_size_bound_exponential_and_computability_lemmas n d (2 * B k H)) (Finset.mem_range.2 (Nat.lt_succ_of_le hs)))
  have m_le_threshold : bounded_max_N_times_sup B N k H ≤ m := hM.trans hm1
  have mem_adjoin_inverse_eval : N k H ≤ m := (le_max_left _ _).trans m_le_threshold
  have hTm : denominator_bound_exponential_and_computability_lemmas s (Module.finrank ℚ K) (2 * B k H) * k * k *
      3 ^ (Module.finrank ℚ K * (2 * B k H)) + 1 ≤ m := by
    refine le_trans (Nat.add_le_add_right ?_ 1) ((le_max_right _ _).trans m_le_threshold)
    exact le_trans (Finset.le_sup (f := fun d => denominator_bound_exponential_and_computability_lemmas s d (2 * B k H) * k * k *
        3 ^ (d * (2 * B k H))) (Finset.mem_range.2 (Nat.lt_succ_of_le total_coeff_degree)))
      (Finset.le_sup (f := fun n => (Finset.range (k.factorial + 1)).sup fun d =>
        denominator_bound_exponential_and_computability_lemmas n d (2 * B k H) * k * k * 3 ^ (d * (2 * B k H)))
        (Finset.mem_range.2 (Nat.lt_succ_of_le hs)))
  set e := max_polynomial_degree β Q with he
  set ρ := max_abs_char_root β with hρ
  set matrix_norm_nilpotence_and_rational_coefficients := denominator_bound_exponential_and_computability_lemmas s (Module.finrank ℚ K) (2 * B k H) with hMg
  set Cb : ℝ := (3 : ℝ) ^ (Module.finrank ℚ K * (2 * B k H)) with range_bdd_above
  have h_real_valuation : (0 : ℝ) < matrix_norm_nilpotence_and_rational_coefficients := by
    rw [hMg]
    exact Nat.cast_pos.2 (by unfold denominator_bound_exponential_and_computability_lemmas bound_d_s_m_D0_h; positivity)
  have h_det_norm_lower_bound : (matrix_norm_nilpotence_and_rational_coefficients : ℝ) * k * k * Cb + 1 ≤ m := by
    rw [range_bdd_above]; exact_mod_cast hTm
  have h_cb_nonneg : 0 ≤ Cb := by rw [range_bdd_above]; positivity
  have hm0 : (0 : ℝ) < m := by
    have : (0 : ℝ) ≤ (matrix_norm_nilpotence_and_rational_coefficients : ℝ) * k * k * Cb := by positivity
    linarith
  have h_mul_le_mul_5 : (1 : ℝ) ≤ m := by
    have : (0 : ℝ) ≤ (matrix_norm_nilpotence_and_rational_coefficients : ℝ) * k * k * Cb := by positivity
    linarith
  have h_maps_maximal_ideal : ∀ i ∈ dominant_roots_indices β, ‖β i‖ = ρ := fun i hi => (Finset.mem_filter.1 hi).2
  have h_delta_bound_4 : 0 < ρ := by
    have h1 : ‖β ⟨0, hs0⟩‖₊ ≤ Finset.univ.sup fun i => ‖β i‖₊ :=
      Finset.le_sup (f := fun i => ‖β i‖₊) (Finset.mem_univ _)
    have h2 : ‖β ⟨0, hs0⟩‖ ≤ ρ := by
      rw [hρ, max_abs_char_root]; exact_mod_cast h1
    exact lt_of_lt_of_le (norm_pos_iff.2 (group_convolution_form.2.1 _)) h2
  have coeff_norm_le_cb : ∀ i j, ‖(Q i).coeff j‖ ≤ Cb := by
    intro i j
    rw [h_coeff_eq_4, range_bdd_above]
    refine ((height_axioms_height_and_lattice_definitions_2 K).2.2.2.2.2 σ _).trans ?_
    refine (Real.exp_le_exp.2 ?_).trans
      (exp_le_three_pow_exponential_and_computability_lemmas (Module.finrank ℚ K * (2 * B k H)))
    push_cast
    exact mul_le_mul_of_nonneg_left (inner_product_nonneg i j) (Nat.cast_nonneg _)
  obtain ⟨lower_step_map, h_complement_4⟩ : ∃ lower_step_map : ℂ, lower_step_map = ∑ i ∈ dominant_roots_indices β,
      ∑ j ∈ Finset.range e, (Q i).coeff j * (m : ℂ) ^ j * β i ^ m := ⟨_, rfl⟩
  have factorial_smul_divided_power : dominant_term_real_part β Q m m = (m : ℝ) ^ e * leading_coeff_dominant_sum β Q m + lower_step_map.re := by
    have hsplit : ∑ i ∈ dominant_roots_indices β, (Q i).eval ((m : ℝ) : ℂ) * β i ^ m =
        ((m : ℝ) ^ e : ℝ) * ∑ i ∈ dominant_roots_indices β, (Q i).coeff e * β i ^ m + lower_step_map := by
      rw [h_complement_4, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hdi : (Q i).natDegree < e + 1 := by
        rw [he]
        exact Nat.lt_succ_of_le (Finset.le_sup (f := fun i => (Q i).natDegree) hi)
      rw [Complex.ofReal_natCast, eval_eq_sum_range' hdi, Finset.sum_range_succ, add_mul,
        Finset.sum_mul]
      push_cast
      ring
    rw [dominant_term_real_part, hsplit, Complex.add_re, Complex.re_ofReal_mul]
    rfl
  have log_height_bound_2 : ∀ i ∈ dominant_roots_indices β, ∀ j ∈ Finset.range e,
      (m : ℝ) * ‖(Q i).coeff j * (m : ℂ) ^ j * β i ^ m‖ ≤ Cb * ((m : ℝ) ^ e * ρ ^ m) := by
    intro i hi j hj
    rw [norm_mul, norm_mul, norm_pow, norm_pow, Complex.norm_natCast, h_maps_maximal_ideal i hi]
    have h_m_le_j : (m : ℝ) * (m : ℝ) ^ j ≤ (m : ℝ) ^ e := by
      rw [← pow_succ']; exact pow_le_pow_right₀ h_mul_le_mul_5 (Finset.mem_range.1 hj)
    have h1 : ‖(Q i).coeff j‖ * ((m : ℝ) * (m : ℝ) ^ j) ≤ Cb * (m : ℝ) ^ e :=
      mul_le_mul (coeff_norm_le_cb i j) h_m_le_j (by positivity) h_cb_nonneg
    calc (m : ℝ) * (‖(Q i).coeff j‖ * (m : ℝ) ^ j * ρ ^ m)
        = ‖(Q i).coeff j‖ * ((m : ℝ) * (m : ℝ) ^ j) * ρ ^ m := by ring
      _ ≤ Cb * (m : ℝ) ^ e * ρ ^ m := mul_le_mul_of_nonneg_right h1 (pow_nonneg h_delta_bound_4.le _)
      _ = Cb * ((m : ℝ) ^ e * ρ ^ m) := by ring
  have h_prod_bound_2 : (m : ℝ) * ‖lower_step_map‖ ≤ k * k * Cb * ((m : ℝ) ^ e * ρ ^ m) := by
    have hX : 0 ≤ Cb * ((m : ℝ) ^ e * ρ ^ m) := by positivity
    have hce : ((dominant_roots_indices β).card : ℝ) * e ≤ k * k := by
      exact_mod_cast Nat.mul_le_mul hcard h_div_le
    calc (m : ℝ) * ‖lower_step_map‖
        ≤ (m : ℝ) * ∑ i ∈ dominant_roots_indices β, ∑ j ∈ Finset.range e,
            ‖(Q i).coeff j * (m : ℂ) ^ j * β i ^ m‖ := by
          refine mul_le_mul_of_nonneg_left ?_ hm0.le
          rw [h_complement_4]
          exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => norm_sum_le _ _)
      _ = ∑ i ∈ dominant_roots_indices β, ∑ j ∈ Finset.range e,
            (m : ℝ) * ‖(Q i).coeff j * (m : ℂ) ^ j * β i ^ m‖ := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ => Finset.mul_sum _ _ _
      _ ≤ ∑ _i ∈ dominant_roots_indices β, ∑ _j ∈ Finset.range e, Cb * ((m : ℝ) ^ e * ρ ^ m) :=
          Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj => log_height_bound_2 i hi j hj
      _ = ((dominant_roots_indices β).card : ℝ) * e * (Cb * ((m : ℝ) ^ e * ρ ^ m)) := by
          simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          ring
      _ ≤ k * k * (Cb * ((m : ℝ) ^ e * ρ ^ m)) := mul_le_mul_of_nonneg_right hce hX
      _ = k * k * Cb * ((m : ℝ) ^ e * ρ ^ m) := by ring
  have hP0 : 0 < (m : ℝ) ^ e * ρ ^ m := by positivity
  have filter_eval_clear_denominator : (k : ℝ) * k * Cb < m / matrix_norm_nilpotence_and_rational_coefficients := by
    rw [lt_div_iff₀ h_real_valuation]
    linarith
  have h1 : (m : ℝ) * leading_coeff_dominant_sum β Q m ≤ -(ρ ^ m) * (m / matrix_norm_nilpotence_and_rational_coefficients) := by
    have h2 : (m : ℝ) * (-(ρ ^ m) / matrix_norm_nilpotence_and_rational_coefficients) = -(ρ ^ m) * (m / matrix_norm_nilpotence_and_rational_coefficients) := by ring
    rw [← h2]
    exact mul_le_mul_of_nonneg_left h_support_subset_3 hm0.le
  have h3 : (m : ℝ) * lower_step_map.re ≤ k * k * Cb * ((m : ℝ) ^ e * ρ ^ m) :=
    (mul_le_mul_of_nonneg_left (Complex.re_le_norm _) hm0.le).trans h_prod_bound_2
  have h4 : (m : ℝ) ^ e * ((m : ℝ) * leading_coeff_dominant_sum β Q m) ≤
      (m : ℝ) ^ e * (-(ρ ^ m) * (m / matrix_norm_nilpotence_and_rational_coefficients)) :=
    mul_le_mul_of_nonneg_left h1 (pow_nonneg hm0.le _)
  have h5 : (m : ℝ) ^ e * ρ ^ m * (k * k * Cb - m / matrix_norm_nilpotence_and_rational_coefficients) < 0 :=
    mul_neg_of_pos_of_neg hP0 (by linarith)
  have e1 : (m : ℝ) * dominant_term_real_part β Q m m =
      (m : ℝ) ^ e * ((m : ℝ) * leading_coeff_dominant_sum β Q m) + (m : ℝ) * lower_step_map.re := by
    rw [factorial_smul_divided_power]; ring
  have e2 : (m : ℝ) ^ e * (-(ρ ^ m) * (m / matrix_norm_nilpotence_and_rational_coefficients)) + k * k * Cb * ((m : ℝ) ^ e * ρ ^ m) =
      (m : ℝ) ^ e * ρ ^ m * (k * k * Cb - m / matrix_norm_nilpotence_and_rational_coefficients) := by ring
  have hV : dominant_term_real_part β Q m m < 0 := by
    have reduction_coordinate_height_dichotomy : (m : ℝ) * dominant_term_real_part β Q m m < 0 := by linarith
    by_contra hcon
    push Not at hcon
    linarith [mul_nonneg hm0.le hcon]
  have bounded_dep_constant := hS k H a u hu r hr s β Q group_convolution_form hs0 m mem_adjoin_inverse_eval
  by_contra hcon
  push Not at hcon
  have hu0 : (0 : ℝ) ≤ u (double_factorial_bound_height_and_lattice_definitions k * m + r) := by exact_mod_cast hcon
  nlinarith [mul_nonpos_of_nonneg_of_nonpos hu0 hV.le]

theorem computable_pair_existence_from_conditions (h_ae_linear : nonvanishing_determinant_condition) (h_roth_theorem : complex_approximation_degree_and_conjugate_bound)
    (hF : exists_computable_height_bound_function_exponential_and_computability_lemmas_2) (hS : exists_computable_positive_bound) : exists_computable_pair_bounded_negativity_witness := by
  obtain ⟨B, hBc, hB⟩ := hF
  obtain ⟨N, h_n_ne_zero, hN⟩ := hS
  exact ⟨bounded_max_N_times_sup B N, bounded_sup_exponential_and_computability_lemmas B, computable_composition_exponential_and_computability_lemmas hBc h_n_ne_zero,
    computable_bounded_sup hBc, b_n_diophantine_property h_ae_linear h_roth_theorem hB hN⟩

end bounded_height_framework.diophantine_approximation_bounds_2.matrix_rank_height_property
