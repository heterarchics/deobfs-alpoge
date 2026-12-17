import Proofs.witt_vector_teichmuller_transfer
import Proofs.growing_function_iterates
import Proofs.canonical_height_bounds
import Proofs.height_norm_integer_bound

noncomputable section
namespace bounded_height_framework.V.algebraic_independence_bounding.matrix_word_data.growth_degree_bounds
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial NumberField Module bounded_height_framework.height_bound_implications.shift_invariance_bounds
open bounded_height_framework.height_bound_monomial_system (log_house discr_log_bound_height_bound_monomial_system)
open bounded_height_framework.V.number_field_p_adic_transfer bounded_height_framework.V.number_field_p_adic_transfer.polynomial_specialize_rename_compat bounded_height_framework.V.number_field_p_adic_transfer.p_adic_valuation_height_identities
open bounded_height_framework.V.number_field_p_adic_transfer.height_norm_existence_bounds bounded_height_framework.V.algebraic_independence_bounding.matrix_word_data

private theorem monotone_in_radius_number_field_approximation_and_witt_vectors {σ F : Type} [Field F] [NumberField F] {κ : ℕ} {R R' : ℝ}
    {y : σ → 𝓞 F} (h : homogeneous_polynomial_vanishing_number_field_p_adic_transfer κ R y) (hR : R ≤ R') : homogeneous_polynomial_vanishing_number_field_p_adic_transfer κ R' y := by
  obtain ⟨H, h0, hh, hc, he⟩ := h
  exact ⟨H, h0, hh, fun a => (hc a).trans hR, he⟩

set_option maxHeartbeats 700000 in
theorem main_thm (theorem_b_approximate_element_in_ideal : approximate_element_in_ideal) {G : ℕ → ℕ} (hG : valuation_structure_valuation_core_properties G)
    (wide : nullstellensatz_witt G) (algebra : witt_coefficient_vanishing G) (short : matrix_nonsingular_approximation G)
    (bound : specialization_height_bound_teichmuller_lift_construction G) {γ α β σ : Type} [Finite γ] [Fintype α] [Fintype β]
    [Finite σ] [DecidableEq σ] (den : MvPolynomial (γ ⊕ α) ℤ) (num : β → MvPolynomial (γ ⊕ α) ℤ)
    (e : σ → α)
    (u : α) {n k d a a' κ E g element_in_image_of_embedding W₀ fixed_point_automorphism T A K₁ k' : ℕ} {Γ : ℕ → ℕ} {r r₁ ρ : ℝ}
    [Fintype (bounded_degree_exponent_type_iterate_growth_coefficient σ κ)] (hn : 0 < n) (hg1 : 1 ≤ g) (h_root_set : a + E ≤ g) (hκ : κ ≤ g)
    (hden : main_estimates_and_descent g den) (hnum : ∀ l, main_estimates_and_descent g (num l)) (hr0 : 0 < r) (hr1 : r ≤ 1)
    (h_r_le_r_prime : r ≤ r₁) (hc_le_n : (short d (bounded_degree_exponent_type_iterate_growth_coefficient σ κ)).choose ≤ element_in_image_of_embedding) (h_min_model : W₀ = κ * k + element_in_image_of_embedding + 2)
    (h_find_spec : fixed_point_automorphism = G g * (k + 1) + 2 * d) (hT : T = k + a * k + (d + 1 + E) * fixed_point_automorphism + 2 * W₀)
    (hA : A = (algebra d g n k a a' κ E hn).choose * T + 1 + a' * W₀ + d * a' * W₀)
    (hΓ : ∀ j, (A : ℝ) + W₀ * d * ∑ i ∈ Finset.range j, (Γ i : ℝ) ≤ r / 4 * Γ j)
    (hK₁ : K₁ = k + d * (2 * fixed_point_automorphism + W₀ + Fintype.card (bounded_degree_exponent_type_iterate_growth_coefficient σ κ) * W₀ +
      (Fintype.card (bounded_degree_exponent_type_iterate_growth_coefficient σ κ)).factorial))
    (hk' : G (d + g + n + k + a + a' + κ + E + ∑ j ∈ Finset.range d, Γ j) + k + 2 + T +
      ∑ j ∈ Finset.range d, Γ j + G (g + 1) + K₁ ≤ k') (k_pos : 0 < k')
    (h_delta_bound_4 : 0 < ρ) (rho_cont_diff : ρ ≤ 1) (rho_le_bound_2 : ρ ≤ r / (4 * (element_in_image_of_embedding + 1)))
    (jacobian_criterion_eq_ghost : ρ ≤ 1 / (8 * E * d ^ 2 + 1))
    (h_rho_le_wide_d : ρ ≤ (wide d (variable_index_type_number_field_p_adic_transfer α β (bounded_degree_exponent_type_iterate_growth_coefficient σ κ))
      (β ⊕ Bool ⊕ (bounded_degree_exponent_type_iterate_growth_coefficient σ κ) × (bounded_degree_exponent_type_iterate_growth_coefficient σ κ)) n (d + 1) k' hn k_pos).choose /
      (G (g + 1) + 1)) :
    ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ (J γ' : ℝ) (c : γ → 𝓞 F) z τ M,
      number_field_data_structure_number_field_p_adic_transfer_2 den num k ρ J c z τ M → 0 ≤ γ' →
      (d * γ' + 1) * J ≤ a * negation_vector (Algebra.norm ℤ (z (.inl u))) →
      (∀ (p : ℕ) [Fact p.Prime], k < p → ¬ (p : ℤ) ∣ M →
        ∀ s : 𝓞 F →+* WittVector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p),
        witt_denominator_power p _ n (β := β) (specialize (s ∘ c) den) ≠ 0 →
        submodule_approximation_condition_number_field_p_adic_transfer_2 p _ n (specialize (s ∘ c) den) (fun l => specialize (s ∘ c) (num l)) e u τ γ' a
          a' κ E k) →
      homogeneous_polynomial_vanishing_number_field_p_adic_transfer κ (r₁ * J) fun i => z (.inl (e i)) := by
  intro F _ _ hd J γ' c z τ M existence_special_eigenvector hγ' hu hK
  have := Fintype.ofFinite σ
  have f_is_additive := height_function_axioms_number_field_p_adic_transfer_3
  obtain ⟨h_bound_result_2, hN₀⟩ := bound γ α den g hden
  have hbq := fun q => bound γ (variable_index_type_number_field_p_adic_transfer α β (bounded_degree_exponent_type_iterate_growth_coefficient σ κ))
    (generator_system den num e u a E Subtype.val q) (g + 1)
    (preserves_degree_bound_under_construction den num e u Subtype.val hg1 h_root_set hκ (fun b => b.2) hden hnum q)
  obtain ⟨-, hc₀⟩ := (algebra d g n k a a' κ E hn).choose_spec
  generalize (algebra d g n k a a' κ E hn).choose = c₀ at hA hc₀
  obtain ⟨-, hC⟩ := (short d (bounded_degree_exponent_type_iterate_growth_coefficient σ κ)).choose_spec
  generalize (short d (bounded_degree_exponent_type_iterate_growth_coefficient σ κ)).choose = algebraic_height_bounds_3 at hc_le_n hC
  obtain ⟨h_rho_prime_prop, snd_3⟩ :=
    (wide d (variable_index_type_number_field_p_adic_transfer α β (bounded_degree_exponent_type_iterate_growth_coefficient σ κ))
      (β ⊕ Bool ⊕ (bounded_degree_exponent_type_iterate_growth_coefficient σ κ) × (bounded_degree_exponent_type_iterate_growth_coefficient σ κ)) n (d + 1) k' hn k_pos).choose_spec
  generalize (wide d (variable_index_type_number_field_p_adic_transfer α β (bounded_degree_exponent_type_iterate_growth_coefficient σ κ))
    (β ⊕ Bool ⊕ (bounded_degree_exponent_type_iterate_growth_coefficient σ κ) × (bounded_degree_exponent_type_iterate_growth_coefficient σ κ)) n (d + 1) k' hn k_pos).choose = ρ'
    at h_rho_le_wide_d h_rho_prime_prop snd_3
  classical
  have h_rho_prime_pos : 0 < ρ' := pos_of_mul_pos_right (one_pos.trans_le h_rho_prime_prop) (Nat.cast_nonneg _)
  generalize hN₂ : G (g + 1) = N₂ at hbq hk' h_rho_le_wide_d
  have hgk : g + 1 ≤ k' := by have := grow_thm_lt_iterate hG (g + 1); omega
  set m := Fintype.card (bounded_degree_exponent_type_iterate_growth_coefficient σ κ) with hm
  by_contra h_20
  have h_log_d_le_e : 1 ≤ discr_log_bound_height_bound_monomial_system F := (f_is_additive F).1
  have h_prod_le_j : 1 ≤ ρ * J := h_log_d_le_e.trans existence_special_eigenvector.discr
  have j_squared_eq_neg_one : 0 < J := lt_of_not_ge fun h => by
    have := mul_le_mul_of_nonneg_left h h_delta_bound_4.le
    linarith
  have rho_j_le_j : ρ * J ≤ J := mul_le_of_le_one_left j_squared_eq_neg_one.le rho_cont_diff
  have hJ1 : 1 ≤ J := h_prod_le_j.trans rho_j_le_j
  have h_discr_log_le_j : discr_log_bound_height_bound_monomial_system F ≤ J := existence_special_eigenvector.discr.trans rho_j_le_j
  have group_convolution_form : ¬ homogeneous_polynomial_vanishing_number_field_p_adic_transfer κ (r * J) fun i => z (.inl (e i)) := fun h =>
    h_20 (monotone_in_radius_number_field_approximation_and_witt_vectors h (mul_le_mul_of_nonneg_right h_r_le_r_prime j_squared_eq_neg_one.le))
  have moller_column_decomposition : 1 ≤ d := by
    have : 0 < finrank ℚ F := Module.finrank_pos
    omega
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast moller_column_decomposition
  have h_le_k : k ≤ k' := by omega
  have h_one_le_kp2 : (2 : ℝ) ≤ k' := by exact_mod_cast (by omega : 2 ≤ k')
  have null_space_span_bound_bounded_integral_element : ∀ l, log_house (z l) ≤ k * J := fun l =>
    (existence_special_eigenvector.size l).1.trans (mul_le_mul_of_nonneg_right (existence_special_eigenvector.size l).2 j_squared_eq_neg_one.le)
  have g_nonzero_tau : ∀ l, 0 ≤ τ l := fun l => le_of_mul_le_mul_right
    (by rw [zero_mul]; exact (height_nonneg_height_bounds_and_polynomial_evaluation f_is_additive (z l)).trans (existence_special_eigenvector.size l).1) j_squared_eq_neg_one
  set D : 𝓞 F := ring_hom_from_pq c (z ∘ Sum.inl) den with hD
  have eval_specialize_eq_d : eval (z ∘ Sum.inl) (specialize c den) = D := eval_specialize_eq c _ den
  have hD0 : D ≠ 0 := existence_special_eigenvector.positive_det_nonzero_entry
  have h_log_house_bound_3 : log_house D ≤ G g * ((k + 1) * J) :=
    have h_inv_k_le_h_j : (0 : ℝ) ≤ k * J := by positivity
    (hN₀ F c ((k + 1) * J) (by linarith) (fun j => by have := existence_special_eigenvector.small j; linarith)).2
      (z ∘ Sum.inl) (fun l => by have := null_space_span_bound_bounded_integral_element (.inl l); simp only [Function.comp]; linarith)
  obtain ⟨ζ, zeta_nonneg, h_height_bound_13, h_nonzero_mul_height_norm_bound⟩ := exists_nonzero_mul_height_norm_bound f_is_additive theorem_b_approximate_element_in_ideal D hD0
  rw [hd] at h_height_bound_13 h_nonzero_mul_height_norm_bound
  set dominates_via : 𝓞 F := ζ * D with h_group
  have h_dominates_nonzero : dominates_via ≠ 0 := mul_ne_zero zeta_nonneg hD0
  set U : 𝓞 F := z (.inl u) ^ a * dominates_via ^ E with hU
  set y : (bounded_degree_exponent_type_iterate_growth_coefficient σ κ) → 𝓞 F :=
    fun b => eval (fun s => z (.inl (e s))) (monomial b.1 1) with hy
  have h_log_house_bound : ∀ b, log_house (y b) ≤ κ * k * J := fun b => by
    have := height_eval_monomial_bound_p_adic_valuation_height_identities f_is_additive b.1 (fun s => z (.inl (e s))) (k * J) (fun s => null_space_span_bound_bounded_integral_element _)
    rw [b.2] at this
    linarith
  obtain ⟨w, hw1, h_nat_log_bound, h_nat_log_bound_2⟩ := exists_nat_log_bound (r * J + κ * k * J + element_in_image_of_embedding * discr_log_bound_height_bound_monomial_system F) (by positivity)
  have h_span_ideal : (element_in_image_of_embedding : ℝ) * discr_log_bound_height_bound_monomial_system F ≤ r * J / 4 := by
    have h1 : (element_in_image_of_embedding : ℝ) * discr_log_bound_height_bound_monomial_system F ≤ element_in_image_of_embedding * (ρ * J) :=
      mul_le_mul_of_nonneg_left existence_special_eigenvector.discr (Nat.cast_nonneg _)
    have h2 : ρ * (4 * (element_in_image_of_embedding + 1)) ≤ r := (le_div_iff₀ (by positivity)).mp rho_le_bound_2
    have h3 := mul_le_mul_of_nonneg_right h2 j_squared_eq_neg_one.le
    have h4 : 0 ≤ ρ * J := by positivity
    linarith
  have hind : ∀ cc : (bounded_degree_exponent_type_iterate_growth_coefficient σ κ) → 𝓞 F, (∀ i, log_house (cc i) ≤ r * J) →
      ∑ i, cc i * y i = 0 → cc = 0 :=
    fun cc hc hs => linear_independence_height_criterion f_is_additive κ (r * J) (by positivity) _ group_convolution_form cc hc hs
  obtain ⟨t, v, det_bound_divisibility, log_height_upper_bound_height_bounds_and_monotonicity⟩ := hC F hd y w (r * J) (κ * k * J) (by positivity) h_log_house_bound
    (by linarith [mul_le_mul_of_nonneg_right hc_le_n (by linarith : (0 : ℝ) ≤ discr_log_bound_height_bound_monomial_system F)]) hind
  set mm : (bounded_degree_exponent_type_iterate_growth_coefficient σ κ) → (bounded_degree_exponent_type_iterate_growth_coefficient σ κ) → 𝓞 F :=
    fun b i => t b * y i + (w : 𝓞 F) * v b i with w_weight
  have h_log_eq : log_house (w : 𝓞 F) = Real.log w := by
    have := height_int_eq_abs f_is_additive (F := F) (w : ℤ)
    rw [Int.cast_natCast] at this
    rw [this, negation_vector]
    push_cast
    rw [abs_of_nonneg (by positivity), max_eq_right (by exact_mod_cast hw1)]
  have hmm : ∀ b i, log_house (mm b i) ≤ Real.log w - r * J / 4 := fun b i => by
    have h1 := (log_height_upper_bound_height_bounds_and_monotonicity b i).1
    have h2 : algebraic_height_bounds_3 * discr_log_bound_height_bound_monomial_system F ≤ element_in_image_of_embedding * discr_log_bound_height_bound_monomial_system F := mul_le_mul_of_nonneg_right hc_le_n (by linarith)
    change log_house (t b * y i + (w : 𝓞 F) * v b i) ≤ _
    linarith
  have h_w0_eq : (W₀ : ℝ) = κ * k + element_in_image_of_embedding + 2 := by rw [h_min_model]; push_cast; ring
  have h_weight_bound_12 : r * J + κ * k * J + element_in_image_of_embedding * J + J ≤ W₀ * J := by
    rw [h_w0_eq]
    have := mul_le_of_le_one_left j_squared_eq_neg_one.le hr1
    linarith
  have h_nonneg_prod_2 : (element_in_image_of_embedding : ℝ) * discr_log_bound_height_bound_monomial_system F ≤ element_in_image_of_embedding * J := mul_le_mul_of_nonneg_left h_discr_log_le_j (Nat.cast_nonneg _)
  have h_infinite_place_2 : Real.log w ≤ W₀ * J := by linarith
  have h_rj_le_log : r * J ≤ Real.log w := by
    have : 0 ≤ κ * k * J + element_in_image_of_embedding * discr_log_bound_height_bound_monomial_system F := by positivity
    linarith
  have h_bounded_family_eq : (fixed_point_automorphism : ℝ) = G g * (k + 1) + 2 * d := by rw [h_find_spec]; push_cast; ring
  have h_divisor : log_house D ≤ fixed_point_automorphism * J := by
    have : (0 : ℝ) ≤ 2 * d * J := by positivity
    rw [h_bounded_family_eq]
    linarith
  have h_log_bound_6 : log_house dominates_via ≤ fixed_point_automorphism * J := by
    have : log_house D + 2 * d * discr_log_bound_height_bound_monomial_system F ≤ fixed_point_automorphism * J := by
      rw [h_bounded_family_eq]
      linarith [mul_le_mul_of_nonneg_left h_discr_log_le_j (by positivity : (0 : ℝ) ≤ 2 * d)]
    linarith
  have h_log_house_bound_2 : log_house ζ ≤ d * fixed_point_automorphism * J := by
    have h1 := height_mul_lower_bound_p_adic_valuation_height_identities f_is_additive ζ D hD0
    rw [hd] at h1
    have h2 : ((d : ℝ) - 1) * log_house D ≤ ((d : ℝ) - 1) * (fixed_point_automorphism * J) :=
      mul_le_mul_of_nonneg_left h_divisor (by linarith)
    linarith
  have u_maximal : log_house U ≤ a * k * J + E * fixed_point_automorphism * J := by
    have h1 := height_mul_le_add_height_bounds_and_polynomial_evaluation f_is_additive (z (.inl u) ^ a) (dominates_via ^ E)
    have h2 := height_pow_le_mul_height_bounds_and_polynomial_evaluation f_is_additive (z (.inl u)) a
    have h3 := height_pow_le_mul_height_bounds_and_polynomial_evaluation f_is_additive dominates_via E
    have h4 : (a : ℝ) * log_house (z (.inl u)) ≤ a * (k * J) :=
      mul_le_mul_of_nonneg_left (null_space_span_bound_bounded_integral_element _) (by positivity)
    have h5 : (E : ℝ) * log_house dominates_via ≤ E * (fixed_point_automorphism * J) := mul_le_mul_of_nonneg_left h_log_bound_6 (by positivity)
    linarith
  have h_log_house_bound_11 : ∀ b i, log_house (mm b i) ≤ W₀ * J := fun b i => by
    have := hmm b i
    linarith [mul_nonneg hr0.le j_squared_eq_neg_one.le]
  have hTR : (T : ℝ) = k + a * k + (d + 1 + E) * fixed_point_automorphism + 2 * W₀ := by rw [hT]; push_cast; ring
  have h_bilinear_action : (T : ℝ) * J = k * J + a * k * J + (d + 1 + E) * fixed_point_automorphism * J + 2 * W₀ * J := by
    rw [hTR]; ring
  have hnn : 0 ≤ k * J ∧ 0 ≤ a * k * J ∧ 0 ≤ fixed_point_automorphism * J ∧ 0 ≤ d * fixed_point_automorphism * J ∧ 0 ≤ E * fixed_point_automorphism * J ∧
      0 ≤ W₀ * J :=
    ⟨by positivity, by positivity, by positivity, by positivity, by positivity, by positivity⟩
  set variable_radius_two := eval_point_construction z ζ dominates_via U (w : 𝓞 F) t v y with hzx
  have log_house_bound : ∀ x, log_house (variable_radius_two (.inr x)) ≤ T * J := by
    rintro (j | b | ⟨b, i, _ | _⟩)
    · fin_cases j
      · change log_house ζ ≤ T * J
        linarith [hnn.1, hnn.2.1, hnn.2.2.1, hnn.2.2.2.2.1, hnn.2.2.2.2.2]
      · change log_house dominates_via ≤ T * J
        linarith [hnn.1, hnn.2.1, hnn.2.2.2.1, hnn.2.2.2.2.1, hnn.2.2.2.2.2]
      · change log_house U ≤ T * J
        linarith [hnn.1, hnn.2.2.1, hnn.2.2.2.1, hnn.2.2.2.2.2]
      · change log_house (w : 𝓞 F) ≤ T * J
        rw [h_log_eq]
        linarith [hnn.1, hnn.2.1, hnn.2.2.1, hnn.2.2.2.1, hnn.2.2.2.2.1, hnn.2.2.2.2.2]
    · change log_house (t b) ≤ T * J
      have := (log_height_upper_bound_height_bounds_and_monotonicity b b).2.1
      linarith [hnn.1, hnn.2.1, hnn.2.2.1, hnn.2.2.2.1, hnn.2.2.2.2.1]
    · change log_house (v b i) ≤ T * J
      have := (log_height_upper_bound_height_bounds_and_monotonicity b i).2.2
      linarith [hnn.1, hnn.2.1, hnn.2.2.1, hnn.2.2.2.1, hnn.2.2.2.2.1]
    · change log_house (mm b i) ≤ T * J
      have := h_log_house_bound_11 b i
      linarith [hnn.1, hnn.2.1, hnn.2.2.1, hnn.2.2.2.1, hnn.2.2.2.2.1, hnn.2.2.2.2.2]
  set h_index_construction : variable_index_type_number_field_p_adic_transfer α β (bounded_degree_exponent_type_iterate_growth_coefficient σ κ) → ℝ :=
    Sum.elim τ (fun x => log_house (variable_radius_two (.inr x)) / J) with h_sum_elim
  have h_mul_vec_eq_zero : h_index_construction (.inr (.inl 3)) = Real.log w / J := by
    change log_house (w : 𝓞 F) / J = _
    rw [h_log_eq]
  have h_log_house_eq_3 : h_index_construction (.inr (.inl 1)) = log_house dominates_via / J := rfl
  have h_length_bound_3 : (k : ℝ) ≤ T := by exact_mod_cast (by rw [hT]; omega : k ≤ T)
  have h_nonneg_and_le_t : ∀ l, 0 ≤ h_index_construction l ∧ h_index_construction l ≤ T := by
    rintro (l | x)
    · exact ⟨g_nonzero_tau l, (existence_special_eigenvector.size l).2.trans h_length_bound_3⟩
    · exact ⟨div_nonneg (height_nonneg_height_bounds_and_polynomial_evaluation f_is_additive _) j_squared_eq_neg_one.le, (div_le_iff₀ j_squared_eq_neg_one).mpr (log_house_bound x)⟩
  set rr := fun q : β ⊕ Bool ⊕ (bounded_degree_exponent_type_iterate_growth_coefficient σ κ) × (bounded_degree_exponent_type_iterate_growth_coefficient σ κ) =>
    specialize c (generator_system den num e u a E Subtype.val q) with h_r_le_r_prime
  have h_alg_extension_eq : ∀ l, eval (z ∘ Sum.inl) (specialize c den) * z (.inr l) =
      eval (z ∘ Sum.inl) (specialize c (num l)) :=
    fun l => by rw [eval_specialize_eq, eval_specialize_eq]; exact existence_special_eigenvector.rel l
  have h_degree_bound_5 : ∀ q, (rr q).totalDegree ≤ k' ∧ (∀ a₀, log_house ((rr q).coeff a₀) ≤ ρ' * J) ∧
      eval variable_radius_two (rr q) = 0 := by
    intro q
    refine ⟨((hbq q).1 (𝓞 F) c).trans hgk, fun a₀ => ?_, ?_⟩
    · have hb := ((hbq q).2 F c (ρ * J) h_prod_le_j (fun j => existence_special_eigenvector.small j)).1 a₀
      have h2 : ρ * (N₂ + 1) ≤ ρ' := (le_div_iff₀ (by positivity)).mp h_rho_le_wide_d
      have h3 := mul_le_mul_of_nonneg_right h2 j_squared_eq_neg_one.le
      linarith
    · have := eval_point_vanishes_reconstruction (specialize c den) (fun l => specialize c (num l)) e u a E
        Subtype.val z ζ (w : 𝓞 F) t v h_alg_extension_eq q
      rw [eval_specialize_eq_d] at this
      change eval variable_radius_two (specialize c (generator_system den num e u a E Subtype.val q)) = 0
      rw [specialize_commutes_with_polynomial_eval]
      exact this
  set P : 𝓞 F := dominates_via * D * (w : 𝓞 F) * (Matrix.of mm).det with hP
  have h_beta_nat_multiple : Algebra.norm ℤ (w : 𝓞 F) = (w : ℤ) ^ d := by
    have h := Algebra.norm_algebraMap (R := ℤ) (S := 𝓞 F) (w : ℤ)
    rw [RingOfIntegers.rank F, hd] at h
    rw [← h]
    congr 1
    simp
  have hw0 : (w : 𝓞 F) ≠ 0 := by
    intro h
    have := h_beta_nat_multiple
    rw [h, Algebra.norm_zero] at this
    exact (pow_ne_zero d (by exact_mod_cast (by omega : w ≠ 0) : (w : ℤ) ≠ 0)) this.symm
  have hP0 : P ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero h_dominates_nonzero hD0) hw0) det_bound_divisibility
  set M' : ℤ := M * Algebra.norm ℤ P with hM'
  have h_m_prime_ne_zero : M' ≠ 0 := mul_ne_zero existence_special_eigenvector.modulus.1 (Algebra.norm_ne_zero_iff.mpr hP0)
  have h_neg_vec_bound_5 : negation_vector M' ≤ k' * J := by
    have h1 := p_adic_mul_le_add M (Algebra.norm ℤ P)
    have h2 := norm_le_finrank_mul_height f_is_additive P
    rw [hd] at h2
    have h3 := height_mul_le_add_height_bounds_and_polynomial_evaluation f_is_additive (dominates_via * D * (w : 𝓞 F)) (Matrix.of mm).det
    have h4 := height_mul_le_add_height_bounds_and_polynomial_evaluation f_is_additive (dominates_via * D) (w : 𝓞 F)
    have h5 := height_mul_le_add_height_bounds_and_polynomial_evaluation f_is_additive dominates_via D
    have reduction_coordinate_height_dichotomy := height_det_bound_p_adic_valuation_height_identities_2 f_is_additive (Matrix.of mm) (W₀ * J) (by positivity) (fun b i => h_log_house_bound_11 b i)
    rw [← hm] at reduction_coordinate_height_dichotomy
    have h7 : log_house P ≤ 2 * fixed_point_automorphism * J + W₀ * J + m * (W₀ * J) + m.factorial := by
      rw [h_log_eq] at h4
      simp only [hP]
      linarith
    have z_sub_x_ne_zero : (m.factorial : ℝ) ≤ m.factorial * J := le_mul_of_one_le_right (by positivity) hJ1
    have h_sub_ne_zero : (d : ℝ) * log_house P ≤ d * (2 * fixed_point_automorphism * J + W₀ * J + m * (W₀ * J) + m.factorial * J) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have eval_sum_result : (K₁ : ℝ) * J ≤ k' * J :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : K₁ ≤ k')) j_squared_eq_neg_one.le
    have hd_one_one : (K₁ : ℝ) * J =
        k * J + d * (2 * fixed_point_automorphism * J + W₀ * J + m * (W₀ * J) + m.factorial * J) := by
      rw [hK₁]; push_cast; ring
    have h12 := existence_special_eigenvector.modulus.2
    linarith
  set s : ℝ := Real.log w / J - r / 4 with hs
  have h_log_div_le : Real.log w / J ≤ W₀ := (div_le_iff₀ j_squared_eq_neg_one).mpr h_infinite_place_2
  have h_log_ratio_bound : r ≤ Real.log w / J := (le_div_iff₀ j_squared_eq_neg_one).mpr h_rj_le_log
  set w_sequence_def : ℕ → ℝ := fun j => if j = 0 then d * (γ' + E * h_index_construction (.inr (.inl 1))) else
    c₀ * T + ∑ i ∈ Finset.range j, ((a' + Γ i) * s + Γ i * (d - 1) * h_index_construction (.inr (.inl 3)))
    with h_bound_9
  have log_height_bound : ∀ i, 0 ≤ (a' + Γ i) * s + Γ i * (d - 1) * h_index_construction (.inr (.inl 3)) := fun i => by
    rw [h_mul_vec_eq_zero]
    have : 0 ≤ s := by rw [hs]; linarith
    have : (0 : ℝ) ≤ d - 1 := by linarith
    positivity
  have h_chain_ratio_sum : ∀ j < d + 1, (fun j => if j = 0 then 1 else Γ (j - 1)) j ≤ k' ∧ 0 ≤ w_sequence_def j ∧
      w_sequence_def j + 1 / k' ≤ (fun j => if j = 0 then 1 else Γ (j - 1)) j *
        (negation_vector (Algebra.norm ℤ (variable_radius_two ((fun j => (Sum.inr (Sum.inl (if j = 0 then 2 else 3)) :
          variable_index_type_number_field_p_adic_transfer α β (bounded_degree_exponent_type_iterate_growth_coefficient σ κ))) j))) / J) := by
    intro j hj
    rcases j with _ | j
    · have h_min_spec : 0 ≤ log_house dominates_via / J := div_nonneg (height_nonneg_height_bounds_and_polynomial_evaluation f_is_additive _) j_squared_eq_neg_one.le
      have radius_two_eq_u : variable_radius_two (.inr (.inl 2)) = U := rfl
      have hB : 0 ≤ (d : ℝ) * (γ' + E * (log_house dominates_via / J)) := by positivity
      suffices hA' : (d : ℝ) * (γ' + E * (log_house dominates_via / J)) + 1 / k' ≤ negation_vector (Algebra.norm ℤ U) / J by
        refine ⟨by simp; omega, by simpa [h_bound_9, h_log_house_eq_3] using hB, by simpa [h_bound_9, h_log_house_eq_3, radius_two_eq_u] using hA'⟩
      have h_norm_ne_zero_2 : Algebra.norm ℤ (z (.inl u)) ≠ 0 := by
        intro h
        rw [h] at hu
        simp only [negation_vector, Int.cast_zero, abs_zero, max_eq_left zero_le_one, Real.log_one,
          mul_zero] at hu
        have : 0 < (d * γ' + 1) * J := by positivity
        linarith
      have norm_nonzero_2 : Algebra.norm ℤ dominates_via ≠ 0 := Algebra.norm_ne_zero_iff.mpr h_dominates_nonzero
      have h_param_bound_3 : negation_vector (Algebra.norm ℤ U) =
          a * negation_vector (Algebra.norm ℤ (z (.inl u))) + E * negation_vector (Algebra.norm ℤ dominates_via) := by
        rw [hU, map_mul, map_pow, map_pow, p_adic_val_mul (pow_ne_zero _ h_norm_ne_zero_2) (pow_ne_zero _ norm_nonzero_2),
          p_adic_val_pow h_norm_ne_zero_2, p_adic_val_pow norm_nonzero_2]
      rw [h_param_bound_3, le_div_iff₀ j_squared_eq_neg_one]
      have v_le_bound_expr : ((d : ℝ) * (γ' + E * (log_house dominates_via / J)) + 1 / k') * J =
          d * γ' * J + d * E * log_house dominates_via + J / k' := by
        field_simp
      rw [v_le_bound_expr]
      have h1 : (d : ℝ) * E * log_house dominates_via ≤ d * E * (log_house D + 2 * d * discr_log_bound_height_bound_monomial_system F) :=
        mul_le_mul_of_nonneg_left h_height_bound_13 (by positivity)
      have h2 : (E : ℝ) * (d * (log_house D - 2 * d * discr_log_bound_height_bound_monomial_system F)) ≤ E * negation_vector (Algebra.norm ℤ dominates_via) :=
        mul_le_mul_of_nonneg_left h_nonzero_mul_height_norm_bound (by positivity)
      have h3 : (d : ℝ) ^ 2 * E * discr_log_bound_height_bound_monomial_system F ≤ d ^ 2 * E * (ρ * J) :=
        mul_le_mul_of_nonneg_left existence_special_eigenvector.discr (by positivity)
      have h4 : ρ * (8 * E * d ^ 2 + 1) ≤ 1 := (le_div_iff₀ (by positivity)).mp jacobian_criterion_eq_ghost
      have h5 : 8 * E * (d : ℝ) ^ 2 * ρ * J ≤ J := by
        have := mul_le_mul_of_nonneg_right h4 j_squared_eq_neg_one.le
        linarith [mul_nonneg h_delta_bound_4.le j_squared_eq_neg_one.le]
      have reduction_coordinate_height_dichotomy : J / k' ≤ J / 2 := div_le_div_of_nonneg_left j_squared_eq_neg_one.le (by norm_num) h_one_le_kp2
      linarith
    · have h_j_def : j < d := by omega
      simp only [Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel, h_bound_9]
      have h_eval_split : Γ j ≤ ∑ i ∈ Finset.range d, Γ i :=
        Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr h_j_def)
      refine ⟨by omega, by
        have := Finset.sum_nonneg fun i (_ : i ∈ Finset.range (j + 1)) => log_height_bound i
        have : 0 ≤ (c₀ : ℝ) * T := by positivity
        linarith, ?_⟩
      change _ ≤ (Γ j : ℝ) * (negation_vector (Algebra.norm ℤ (w : 𝓞 F)) / J)
      have h_neg_norm : negation_vector (Algebra.norm ℤ (w : 𝓞 F)) = d * Real.log w := by
        rw [h_beta_nat_multiple, p_adic_val_pow (by exact_mod_cast (by omega : w ≠ 0)), negation_vector]
        push_cast
        rw [abs_of_nonneg (by positivity), max_eq_right (by exact_mod_cast hw1)]
      rw [h_neg_norm, Finset.sum_range_succ, h_mul_vec_eq_zero]
      simp only [h_mul_vec_eq_zero] at log_height_bound
      have hsum : ∑ i ∈ Finset.range j, ((a' + Γ i) * s + Γ i * (d - 1) * (Real.log w / J)) ≤
          j * ((a' : ℝ) * W₀) + W₀ * d * ∑ i ∈ Finset.range j, (Γ i : ℝ) := by
        refine (Finset.sum_le_sum (g := fun i => (a' : ℝ) * W₀ + W₀ * d * Γ i)
          fun i _ => ?_).trans_eq (by rw [Finset.sum_add_distrib, Finset.sum_const,
            Finset.card_range, nsmul_eq_mul, ← Finset.mul_sum])
        have h1 : ((a' : ℝ) + Γ i) * s ≤ (a' + Γ i) * W₀ :=
          mul_le_mul_of_nonneg_left (by rw [hs]; linarith) (by positivity)
        have h2 : (Γ i : ℝ) * (d - 1) * (Real.log w / J) ≤ Γ i * (d - 1) * W₀ :=
          mul_le_mul_of_nonneg_left h_log_div_le (mul_nonneg (by positivity) (by linarith))
        linarith
      have hG' := hΓ j
      have h_coeff_bounded : (A : ℝ) = c₀ * T + 1 + a' * W₀ + d * a' * W₀ := by rw [hA]; push_cast; ring
      rw [h_coeff_bounded] at hG'
      have h3 : (j : ℝ) * (a' * W₀) ≤ d * (a' * W₀) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast h_j_def.le) (by positivity)
      have h4 : (a' : ℝ) * s ≤ a' * W₀ :=
        mul_le_mul_of_nonneg_left (by rw [hs]; linarith) (by positivity)
      have h5 : 1 / (k' : ℝ) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
      have h_witness_37 : (Γ j : ℝ) * s = Γ j * (Real.log w / J) - r / 4 * Γ j := by rw [hs]; ring
      have reduction_coordinate_height_dichotomy : (Γ j : ℝ) * (d * Real.log w / J) = Γ j * d * (Real.log w / J) := by ring
      linarith only [hsum, hG', h3, h4, h5, h_witness_37, reduction_coordinate_height_dichotomy]
  obtain ⟨p, hp, h_radius_bound_3, h_mem_filter_snd, hkp, hnorm, h_homogeneous_in_set⟩ := snd_3 F hd J variable_radius_two rr
    (fun j => .inr (.inl (if j = 0 then 2 else 3))) (fun j => if j = 0 then 1 else Γ (j - 1)) h_index_construction
    w_sequence_def M' (existence_special_eigenvector.discr.trans (mul_le_mul_of_nonneg_right (h_rho_le_wide_d.trans (div_le_self h_rho_prime_pos.le
      (by linarith [(Nat.cast_nonneg N₂ : (0 : ℝ) ≤ N₂)]))) j_squared_eq_neg_one.le))
    (by
      rintro (l | x)
      · exact ⟨(existence_special_eigenvector.size l).1, (existence_special_eigenvector.size l).2.trans (by exact_mod_cast h_le_k)⟩
      · refine ⟨le_of_eq (by simp only [h_sum_elim, Sum.elim_inr]; field_simp), ?_⟩
        exact (h_nonneg_and_le_t (.inr x)).2.trans (by exact_mod_cast (by omega : T ≤ k')))
    h_degree_bound_5 h_chain_ratio_sum h_m_prime_ne_zero h_neg_vec_bound_5
  have := hp
  have scalar_point_eq_zero : ∀ i, WittVector.constantCoeff (h_radius_bound_3 i P) ≠ 0 := by
    intro i h
    apply h_mem_filter_snd
    have h1 : WittVector.constantCoeff (∏ j, h_radius_bound_3 j P) = 0 := by
      rw [map_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ i) h
    rw [hnorm P, map_intCast] at h1
    exact dvd_mul_of_dvd_right ((CharP.intCast_eq_zero_iff (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) p _).mp h1) M
  have hcc : ∀ i, WittVector.constantCoeff (h_radius_bound_3 i D) ≠ 0 := fun i => by
    have := scalar_point_eq_zero i
    rw [hP, map_mul, map_mul, map_mul, map_mul, map_mul, map_mul] at this
    exact right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul this))
  have heval : ∀ i, eval (fun l => h_radius_bound_3 i (z (.inl l))) (specialize (h_radius_bound_3 i ∘ c) den) = h_radius_bound_3 i D :=
    fun i => by
      rw [eval_specialize_eq, hD, mv_eval_map_commutes]
      rfl
  have den_le_n : ∀ i, witt_denominator_power p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n (β := β) (specialize (h_radius_bound_3 i ∘ c) den) ≠ 0 := by
    intro i h0
    have h1 := eval_witt_poly_coeff_identity (K := probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (S := probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) hn
      (specialize (h_radius_bound_3 i ∘ c) den) (fun l => h_radius_bound_3 i (z l))
    rw [h0, map_zero] at h1
    have h2 : witt_eval_hom_witt_vector_polynomial_idioms p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) ((fun l => h_radius_bound_3 i (z l)) ∘ Sum.inl)
        (specialize (h_radius_bound_3 i ∘ c) den) = h_radius_bound_3 i D := by
      rw [← heval i]
      simp only [witt_eval_hom_witt_vector_polynomial_idioms, coe_eval₂Hom, Algebra.algebraMap_self, WittVector.map_id]
      rfl
    rw [h2] at h1
    exact hcc i (pow_eq_zero_iff (pow_ne_zero _ (Fact.out : p.Prime).ne_zero) |>.mp h1.symm)
  have witt_vector_prop := h_homogeneous_in_set
  have h_sum_elim_eq : (fun q : (β ⊕ Bool ⊕ (bounded_degree_exponent_type_iterate_growth_coefficient σ κ) ×
      (bounded_degree_exponent_type_iterate_growth_coefficient σ κ)) × Fin d =>
      eval₂ ((WittVector.map C).comp (h_radius_bound_3 q.2))
        (fun l => teichm_ller_lift p (fun _ : variable_index_type_number_field_p_adic_transfer α β (bounded_degree_exponent_type_iterate_growth_coefficient σ κ) × Fin d => n)
          (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (l, q.2)) (rr q.1)) =
      fun q => eval₂ (WittVector.map C)
        (fun l => teichm_ller_lift p (fun _ : variable_index_type_number_field_p_adic_transfer α β (bounded_degree_exponent_type_iterate_growth_coefficient σ κ) × Fin d => n)
          (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (l, q.2))
        (constraint_polynomial_system_number_field_p_adic_transfer (specialize (h_radius_bound_3 q.2 ∘ c) den) (fun l => specialize (h_radius_bound_3 q.2 ∘ c) (num l))
          e u a E Subtype.val q.1) := by
    funext q
    rw [← eval₂_map, h_r_le_r_prime, map_specialize_eq_specialize_comp, specialize_commutes_with_polynomial_eval]
  rw [h_sum_elim_eq] at witt_vector_prop
  obtain ⟨i, hi⟩ := hc₀ Γ k' (by omega) p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) α β σ (bounded_degree_exponent_type_iterate_growth_coefficient σ κ)
    (fun i => specialize (h_radius_bound_3 i ∘ c) den) (fun i l => specialize (h_radius_bound_3 i ∘ c) (num l)) e u
    Subtype.val h_index_construction γ' T s w_sequence_def (fun i => h_bound_result_2 _ _) Subtype.val_injective
    (fun b hb => ⟨⟨b, hb⟩, rfl⟩) h_nonneg_and_le_t
    (fun b i => by
      change log_house (mm b i) / J ≤ s
      rw [div_le_iff₀ j_squared_eq_neg_one, hs, sub_mul, div_mul_cancel₀ _ j_squared_eq_neg_one.ne']
      linarith [hmm b i])
    (fun i => hK p (by omega) (fun h => h_mem_filter_snd (dvd_mul_of_dvd_left h _)) (h_radius_bound_3 i) (den_le_n i))
    (le_of_eq (by rw [h_bound_9]; simp))
    (fun j hj => le_of_eq (by rw [h_bound_9]; simp))
    (fun q => h_radius_bound_3 q.2 (variable_radius_two q.1)) witt_vector_prop
  have hdet' : (Matrix.of fun b j => h_radius_bound_3 i (variable_radius_two (.inr (.inr (.inr (b, j, true)))))).det =
      h_radius_bound_3 i (Matrix.of mm).det := by
    rw [RingHom.map_det]
    rfl
  have H_product_rule : h_radius_bound_3 i dominates_via * eval (fun l => h_radius_bound_3 i (z (.inl l))) (specialize (h_radius_bound_3 i ∘ c) den) *
      h_radius_bound_3 i (w : 𝓞 F) * (Matrix.of fun b j => h_radius_bound_3 i (variable_radius_two (.inr (.inr (.inr (b, j, true)))))).det =
      h_radius_bound_3 i P := by
    rw [heval, hdet', hP]
    simp only [map_mul]
  exact scalar_point_eq_zero i (by rw [← H_product_rule]; exact hi)

end bounded_height_framework.V.algebraic_independence_bounding.matrix_word_data.growth_degree_bounds
