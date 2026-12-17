module
public import Proofs.gaussian_theta_degree_bound
public import Proofs.minpoly_separation_bounds

@[expose] public section

noncomputable section

namespace bounded_height_framework.gaussian_theta_transformations

open MvPolynomial NumberField Height Module table_data

open bounded_height_framework.gaussian_theta_transformations.finite_place_log_height_decomposition

private lemma finite_support_sum_finite_places {K : Type} [Field K] [NumberField K] {S : Finset ℕ}
    (hS : ∀ q ∈ S, q.Prime) (f : FinitePlace K → ℝ) :
    ∑ᶠ (w : FinitePlace K) (_ : w ∈ places_above_primes K S), f w =
      ∑ w ∈ (places_above_finite_primes_are_finite (K := K) hS).toFinset, f w :=
  finsum_mem_eq_finite_toFinset_sum f (places_above_finite_primes_are_finite hS)

private lemma primitive_element_log_identity {K : Type} [Field K] [NumberField K] {S : Finset ℕ}
    (hS : ∀ q ∈ S, q.Prime) {ι : Type} [Finite ι] {l : K} {x : ι → K} (hl : l ≠ 0)
    (hprim : ∀ q ∈ S, unimodular_at_prime q (fun i => l * x i)) :
    finite_place_log_sum_finite_place_log_height_decomposition S l = -finite_place_sup_log_sum S x := by
  have key : ∀ w ∈ (places_above_finite_primes_are_finite (K := K) hS).toFinset,
      Real.log (w l) = -Real.log (⨆ i, w (x i)) := by
    intro w hw
    obtain ⟨q, hq, hqw⟩ := (Set.Finite.mem_toFinset _).mp hw
    have h1 := sup_finite_place_eq_one_under_congruence (hprim q hq) w hqw
    simp only [map_mul] at h1
    rw [← Real.mul_iSup_of_nonneg (apply_nonneg w l)] at h1
    have hpos : 0 < w l := FinitePlace.pos_iff.mpr hl
    have h2 : (⨆ i, w (x i)) = (w l)⁻¹ := eq_inv_of_mul_eq_one_right h1
    rw [h2, Real.log_inv, neg_neg]
  unfold finite_place_log_sum_finite_place_log_height_decomposition finite_place_sup_log_sum
  rw [finite_support_sum_finite_places hS, finite_support_sum_finite_places hS, Finset.sum_congr rfl key,
    Finset.sum_neg_distrib]

private lemma primitive_element_log_additivity {K : Type} [Field K] [NumberField K] {S : Finset ℕ}
    (hS : ∀ q ∈ S, q.Prime) {ι : Type} [Finite ι] {l G : K} {W : ι → K} (hl : l ≠ 0)
    (hG : G ≠ 0) (k : ℕ) (hprim : ∀ q ∈ S, unimodular_at_prime q (fun i => l ^ k * W i / G)) :
    finite_place_log_sum_finite_place_log_height_decomposition S G = k * finite_place_log_sum_finite_place_log_height_decomposition S l + finite_place_sup_log_sum S W := by
  have key : ∀ w ∈ (places_above_finite_primes_are_finite (K := K) hS).toFinset,
      Real.log (w G) = k * Real.log (w l) + Real.log (⨆ i, w (W i)) := by
    intro w hw
    obtain ⟨q, hq, hqw⟩ := (Set.Finite.mem_toFinset _).mp hw
    have h1 := sup_finite_place_eq_one_under_congruence (hprim q hq) w hqw
    have point_map_eval : 0 < w G := FinitePlace.pos_iff.mpr hG
    have ring_equiv_mul_div_identity : 0 < w l := FinitePlace.pos_iff.mpr hl
    have h3 : ∀ i, w (l ^ k * W i / G) = (w l ^ k * (w G)⁻¹) * w (W i) := by
      intro i
      rw [map_div₀, map_mul, map_pow]
      ring
    simp only [h3] at h1
    rw [← Real.mul_iSup_of_nonneg (by positivity)] at h1
    have h4 : (⨆ i, w (W i)) = w G / w l ^ k := by
      field_simp at h1 ⊢
      linarith
    rw [h4, Real.log_div point_map_eval.ne' (by positivity), Real.log_pow]
    ring
  unfold finite_place_log_sum_finite_place_log_height_decomposition finite_place_sup_log_sum
  rw [finite_support_sum_finite_places hS, finite_support_sum_finite_places hS, finite_support_sum_finite_places hS,
    Finset.sum_congr rfl key, Finset.sum_add_distrib, Finset.mul_sum]

private lemma height_upper_bound_infinite_places {K : Type} [Field K] [NumberField K] {ι : Type} [Finite ι] {G : K}
    {W : ι → K} {B : ℝ} (hG : G ≠ 0) (hb : ∀ v : InfinitePlace K, ∀ i, v (W i / G) ≤ Real.exp B)
    (hpos : ∀ v : InfinitePlace K, ∃ i, 0 < v (W i)) :
    infinite_place_sup_log_sum W ≤ ∑ v : InfinitePlace K, (v.mult : ℝ) * Real.log (v G) + B * finrank ℚ K := by
  have key : ∀ v : InfinitePlace K,
      (v.mult : ℝ) * Real.log (⨆ i, v (W i)) ≤ (v.mult : ℝ) * Real.log (v G) + v.mult * B := by
    intro v
    obtain ⟨i₀, hi₀⟩ := hpos v
    have point_map_eval : 0 < v G := v.pos_iff.mpr hG
    have hbdd : BddAbove (Set.range fun i => v (W i)) := (Set.finite_range _).bddAbove
    have hsup : 0 < ⨆ i, v (W i) := lt_of_lt_of_le hi₀ (le_ciSup hbdd i₀)
    have hle : (⨆ i, v (W i)) ≤ v G * Real.exp B := by
      have : Nonempty ι := ⟨i₀⟩
      refine ciSup_le fun i => ?_
      have := hb v i
      rw [map_div₀, div_le_iff₀ point_map_eval] at this
      linarith
    have := Real.log_le_log hsup hle
    rw [Real.log_mul point_map_eval.ne' (Real.exp_pos B).ne', Real.log_exp] at this
    have hm : (0 : ℝ) ≤ v.mult := Nat.cast_nonneg _
    nlinarith
  unfold infinite_place_sup_log_sum
  calc ∑ v : InfinitePlace K, (v.mult : ℝ) * Real.log (⨆ i, v (W i))
      ≤ ∑ v : InfinitePlace K, ((v.mult : ℝ) * Real.log (v G) + v.mult * B) :=
        Finset.sum_le_sum fun v _ => key v
    _ = _ := by
      have aeval_homogeneous_scaling_span_integrality_transcendence : (∑ v : InfinitePlace K, (v.mult : ℝ)) = finrank ℚ K := by
        exact_mod_cast InfinitePlace.sum_mult_eq
      rw [Finset.sum_add_distrib, ← Finset.sum_mul, aeval_homogeneous_scaling_span_integrality_transcendence]
      ring

private lemma height_lower_bound_infinite_places {K : Type} [Field K] [NumberField K] {ι : Type} [Finite ι]
    {x : ι → K} {B : ℝ} (ideal_restriction_norm_bound : ∀ v : InfinitePlace K, ∃ i, Real.exp (-B) ≤ v (x i)) :
    -B * finrank ℚ K ≤ infinite_place_sup_log_sum x := by
  have key : ∀ v : InfinitePlace K, (v.mult : ℝ) * -B ≤ (v.mult : ℝ) * Real.log (⨆ i, v (x i)) := by
    intro v
    obtain ⟨i₀, hi₀⟩ := ideal_restriction_norm_bound v
    have hbdd : BddAbove (Set.range fun i => v (x i)) := (Set.finite_range _).bddAbove
    have h1 : Real.exp (-B) ≤ ⨆ i, v (x i) := hi₀.trans (le_ciSup hbdd i₀)
    have h2 := Real.log_le_log (Real.exp_pos _) h1
    rw [Real.log_exp] at h2
    exact mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _)
  unfold infinite_place_sup_log_sum
  have aeval_homogeneous_scaling_span_integrality_transcendence : (∑ v : InfinitePlace K, (v.mult : ℝ)) = finrank ℚ K := by
    exact_mod_cast InfinitePlace.sum_mult_eq
  calc -B * finrank ℚ K = ∑ v : InfinitePlace K, (v.mult : ℝ) * -B := by
        rw [← Finset.sum_mul, aeval_homogeneous_scaling_span_integrality_transcendence]
        ring
    _ ≤ _ := Finset.sum_le_sum fun v _ => key v

private lemma rational_log_ratio_expansion {S : Finset ℕ} (hS : ∀ q ∈ S, q.Prime) {A A' P Q P' Q' R : ℚ}
    (hA : A ≠ 0) (hA' : A' ≠ 0) (hP : P ≠ 0) (hQ : Q ≠ 0) (hP' : P' ≠ 0) (hQ' : Q' ≠ 0)
    (hR : R ≠ 0) (a' k m₁ m₂ : ℕ) :
    weighted_prime_log_sum_finite_place_log_height_decomposition S (A ^ a' * (P * Q) ^ k * R ^ m₁ / (A' ^ a' * (P' * Q') ^ k * R ^ m₂)) =
      a' * weighted_prime_log_sum_finite_place_log_height_decomposition S A + k * (weighted_prime_log_sum_finite_place_log_height_decomposition S P + weighted_prime_log_sum_finite_place_log_height_decomposition S Q) + m₁ * weighted_prime_log_sum_finite_place_log_height_decomposition S R -
        (a' * weighted_prime_log_sum_finite_place_log_height_decomposition S A' + k * (weighted_prime_log_sum_finite_place_log_height_decomposition S P' + weighted_prime_log_sum_finite_place_log_height_decomposition S Q') + m₂ * weighted_prime_log_sum_finite_place_log_height_decomposition S R) := by
  have hPQ := mul_ne_zero hP hQ
  have hPQ' := mul_ne_zero hP' hQ'
  rw [weighted_prime_count_div hS (by positivity) (by positivity), weighted_prime_count_mul hS (by positivity) (by positivity),
    weighted_prime_count_mul hS (by positivity) (by positivity), weighted_prime_count_mul hS (by positivity) (by positivity),
    weighted_prime_count_mul hS (by positivity) (by positivity), weighted_prime_count_pow hS hA, weighted_prime_count_pow hS hA',
    weighted_prime_count_pow hS hPQ, weighted_prime_count_pow hS hPQ', weighted_prime_count_pow hS hR, weighted_prime_count_pow hS hR, weighted_prime_count_mul hS hP hQ,
    weighted_prime_count_mul hS hP' hQ']

private lemma real_inequality_main_estimate
    {a a' g e k m B ℓ d d₀ d' r ln hW hT δ linear_recurrence_and_polynomial_bounds ideal_saturation_main_theorems h_submodule_expr SubmoduleExpression algebraic_extension_properties is_fourier_type x_value x_real X : ℝ}
    (ha : 0 ≤ a) (ha' : 0 ≤ a') (hg : 0 ≤ g) (he : 0 ≤ e) (hB : 0 ≤ B) (hℓ : 0 ≤ ℓ)
    (hd₀ : 0 < d₀) (hr : 1 ≤ r) (hdr : d' = d₀ * r) (d_prime_le_d : d' ≤ d) (d0_le_d : d₀ ≤ d) (hrd : r ≤ d)
    (hX : X = a' * ln + g * a * (linear_recurrence_and_polynomial_bounds + ideal_saturation_main_theorems) + (m - (a * (e - g * k) + 1)) * -(-is_fourier_type) -
      (a' * x_value + g * a * (x_real + -(k * -is_fourier_type + SubmoduleExpression)) + m * -(-is_fourier_type)))
    (hSC : -d₀ * B * d' ≤ linear_recurrence_and_polynomial_bounds) (h_w_bound_4 : h_submodule_expr ≤ ideal_saturation_main_theorems + B * d') (h_w_decomposition : hW = h_submodule_expr + SubmoduleExpression)
    (h_rht_eq : r * hT = algebraic_extension_properties + is_fourier_type) (hAx : -B * d' ≤ algebraic_extension_properties) (lower_bound_l : x_value ≤ ℓ)
    (h_bound_le_2 : x_real ≤ r * (δ + 2 * ℓ)) :
    a' * ln + a * d' * (g * (hW / d') - e * (hT / d₀) - g * (δ / d₀)) - d' * (hT / d₀) -
      ((g * d * (d + 1) + e * d + d) * B + (2 * g * d + 1) * ℓ) * (a + a' + 1) ≤ X := by
  have hd' : 0 < d' := by
    rw [hdr]
    exact mul_pos hd₀ (by linarith)
  have moller_character_formula : 0 ≤ d := by linarith
  have h_d0_nonneg : 0 ≤ d₀ := hd₀.le
  have hr0 : 0 ≤ r := by linarith
  have d_prime_nonneg : 0 ≤ d' := hd'.le
  have hga : 0 ≤ g * a := by positivity
  have hae : 0 ≤ a * e + 1 := by positivity
  have valuation_subring_matrix_transfer := mul_le_mul_of_nonneg_left hSC hga
  have lie_adjoint_and_bilinear_forms : g * a * (hW - B * d') ≤ g * a * (ideal_saturation_main_theorems + SubmoduleExpression) := mul_le_mul_of_nonneg_left (by linarith) hga
  have gaussian_sum_period_domain : (a * e + 1) * is_fourier_type ≤ (a * e + 1) * (r * hT + B * d') :=
    mul_le_mul_of_nonneg_left (by linarith) hae
  have local_invariant_smooth := mul_le_mul_of_nonneg_left lower_bound_l ha'
  have almost_finite_zeros := mul_le_mul_of_nonneg_left h_bound_le_2 hga
  have hL : a * d' * (g * (hW / d') - e * (hT / d₀) - g * (δ / d₀)) - d' * (hT / d₀) =
      a * g * hW - a * e * r * hT - a * g * r * δ - r * hT := by
    rw [hdr]
    field_simp
  have product_manifold_block_decomposition : g * a * (d₀ * B * d') ≤ g * a * (d * B * d) := by gcongr
  have h_mul_inequality : g * a * (B * d') ≤ g * a * (B * d) := by gcongr
  have matrix_auxiliary_linear_relation_existence : (a * e + 1) * (B * d') ≤ (a * e + 1) * (B * d) := by gcongr
  have bounded_rational_combination : g * a * (r * (2 * ℓ)) ≤ g * a * (d * (2 * ℓ)) := by gcongr
  have height_bound_implications : 0 ≤ g * d * (d + 1) * B * (a' + 1) := by positivity
  have N2 : 0 ≤ e * d * B * (a' + 1) := by positivity
  have projective_three_points : 0 ≤ d * B * (a + a') := by positivity
  have ideal_power_membership : 0 ≤ 2 * g * d * ℓ * (a' + 1) := by positivity
  have prime_ideal_divisibility_tools : 0 ≤ ℓ * (a + 1) := by positivity
  rw [hX]
  linarith [valuation_subring_matrix_transfer, lie_adjoint_and_bilinear_forms, gaussian_sum_period_domain, local_invariant_smooth, almost_finite_zeros, product_manifold_block_decomposition, h_mul_inequality, matrix_auxiliary_linear_relation_existence, bounded_rational_combination, height_bound_implications, N2, projective_three_points, ideal_power_membership, prime_ideal_divisibility_tools, hL]

private theorem height_lower_bound_number_field_gaussian_theta_transformations (𝒞 : Cone) (g e d : ℕ) (K C₀ : ℝ) (c₀ : ℕ) (a₀ : 𝒞.θ)
    (α : 𝒞.A) (a a' : ℕ)
    (L L' : Type) [Field L] [NumberField L] [Field L'] [NumberField L'] [Algebra L L']
    (t : 𝒞.θ → L) (y : 𝒞.η → L') (D nonvanishing_product_condition_index_type : table_data 𝒞 L L') (n sc_J_pow_floor : ℤ) (S : Finset ℕ)
    (cone_satisfaction_2 : 𝒞.cone_satisfaction d K a₀ α t y) (hD : D.moment_condition g t y)
    (h_param_power_bound : D.height_bound_condition_cone_data_arithmetic_conditions C₀ t y) (hS : ∀ q ∈ S, q.Prime) (hout : D.good_outside_finset S n t y)
    (hn : 0 < n) (h_last_hyp_3 : nonvanishing_product_condition_index_type.moment_condition g t y) (hprim : nonvanishing_product_condition_index_type.good_reduction_condition_cone_data_arithmetic_conditions S c₀ t y) (hnS : 0 < sc_J_pow_floor)
    (complex_sign_to_zmod2 : ∀ q ∈ S, padicValInt q sc_J_pow_floor ≤ padicValNat q c₀) :
    (a' : ℝ) * Real.log n + a * finrank ℚ L' * (g * (logHeight
        (fun f => aeval (𝒞.cone_combined_map t y) (𝒞.W f)) / finrank ℚ L') - e * normalized_log_height_gaussian_theta_transformations_2 t -
        g * (Real.log |(discr L : ℝ)| / finrank ℚ L)) - finrank ℚ L' * normalized_log_height_gaussian_theta_transformations_2 t -
        (((g * d * (d + 1) + e * d + d : ℕ) : ℝ) * |C₀| +
          ((2 * g * d + 1 : ℕ) : ℝ) * Real.log (c₀ + 1)) * (a + a' + 1) ≤
      Real.log (smooth_part_product S (ratio_quantity D nonvanishing_product_condition_index_type n sc_J_pow_floor g e a a').num) := by
  have : FiniteDimensional L L' := Module.Finite.of_restrictScalars_finite ℚ L L'
  obtain ⟨iterated_deriv_eq, -, -, -, height_of_finite_family_nonneg, ⟨f₀, hf₀⟩, -⟩ := cone_satisfaction_2
  obtain ⟨-, h_bound_51, hDs, h_remaining_15, -⟩ := hD
  obtain ⟨-, h_second_component_12, h_s_exists_2, h_s_upper_bound, -⟩ := h_last_hyp_3
  obtain ⟨-, -, -, h_fourth_component, rep_zero_witness, h_result_20, -⟩ := h_param_power_bound
  obtain ⟨h_weight_bound, -, h_prim_witness⟩ := hprim
  have hB : 0 ≤ |C₀| := abs_nonneg C₀
  have h_exp_mono : Real.exp (-|C₀|) ≤ Real.exp (-C₀) :=
    Real.exp_le_exp.mpr (neg_le_neg (le_abs_self C₀))
  have exp_le_abs : Real.exp C₀ ≤ Real.exp |C₀| := Real.exp_le_exp.mpr (le_abs_self C₀)
  have hℓ : 0 ≤ Real.log ((c₀ : ℝ) + 1) :=
    Real.log_nonneg (by have := c₀.cast_nonneg (α := ℝ); linarith)
  have hd₀ : (0 : ℝ) < finrank ℚ L := by exact_mod_cast Module.finrank_pos
  have hr1 : (1 : ℝ) ≤ finrank L L' := by exact_mod_cast Module.finrank_pos
  have h_finrank_pos_7 : (1 : ℝ) ≤ finrank ℚ L := by exact_mod_cast Module.finrank_pos
  have hdr : (finrank ℚ L' : ℝ) = finrank ℚ L * finrank L L' := by
    exact_mod_cast (Module.finrank_mul_finrank ℚ L L').symm
  have d_prime_le_d : (finrank ℚ L' : ℝ) ≤ d := by exact_mod_cast iterated_deriv_eq
  have d0_le_d : (finrank ℚ L : ℝ) ≤ d := by nlinarith
  have hrd : (finrank L L' : ℝ) ≤ d := by nlinarith
  have aeval_homogeneous_scaling_span_integrality_transcendence : (∑ v : InfinitePlace L', (v.mult : ℝ)) = finrank ℚ L' := by
    exact_mod_cast InfinitePlace.sum_mult_eq
  have aux_hypothesis :
      algebraMap L L' (Polynomial.aeval D.sc_nnreal (Polynomial.derivative (minpoly ℚ D.sc_nnreal))) ≠ 0 :=
    (map_ne_zero _).mpr (minimal_polynomial_derivative_nonzero _)
  have aux_claim :
      algebraMap L L' (Polynomial.aeval nonvanishing_product_condition_index_type.sc_nnreal (Polynomial.derivative (minpoly ℚ nonvanishing_product_condition_index_type.sc_nnreal))) ≠ 0 :=
    (map_ne_zero _).mpr (minimal_polynomial_derivative_nonzero _)
  have h_norm_nonzero : algebraMap L L' (nonvanishing_product_condition_index_type.s / D.s) ≠ 0 := (map_ne_zero _).mpr (div_ne_zero h_s_exists_2 hDs)
  have existence_special_eigenvector : ∀ (E : table_data 𝒞 L L') (i : 𝒞.θ),
      E.lift_to_away_den t y (Sum.inl i) = algebraMap L L' (E.s * t i) := fun _ _ => rfl
  have hW : ∀ (E : table_data 𝒞 L L') (f : 𝒞.Φ), aeval (E.lift_to_away_den t y) (𝒞.W f) =
      algebraMap L L' E.s ^ 𝒞.k₁ * aeval (𝒞.cone_combined_map t y) (𝒞.W f) :=
    fun E f => aeval_cone_decomposition 𝒞 E.s t y f
  have hsS : algebraMap L L' nonvanishing_product_condition_index_type.s = algebraMap L L' (nonvanishing_product_condition_index_type.s / D.s) * algebraMap L L' D.s := by
    rw [← map_mul, div_mul_cancel₀ _ hDs]
  have hxS : (fun i => nonvanishing_product_condition_index_type.lift_to_away_den t y (Sum.inl i)) =
      fun i => algebraMap L L' (nonvanishing_product_condition_index_type.s / D.s) * D.lift_to_away_den t y (Sum.inl i) := by
    funext i
    rw [existence_special_eigenvector, existence_special_eigenvector, map_mul, map_mul, hsS, mul_assoc]
  have trace_decomp_witness : nonvanishing_product_condition_index_type.omega t y = fun f =>
      algebraMap L L' (nonvanishing_product_condition_index_type.s / D.s) ^ 𝒞.k₁ * aeval (D.lift_to_away_den t y) (𝒞.W f) / nonvanishing_product_condition_index_type.G := by
    funext f
    simp only [table_data.omega]
    rw [hW, hW, hsS, mul_pow, mul_assoc]
  have is_homogeneous_3 : finite_place_log_sum_finite_place_log_height_decomposition S (algebraMap L L' (nonvanishing_product_condition_index_type.s / D.s)) =
      -finite_place_sup_log_sum S (fun i => D.lift_to_away_den t y (Sum.inl i)) :=
    primitive_element_log_identity hS h_norm_nonzero fun q hq => by
      have := (h_prim_witness q hq).1
      rw [hxS] at this
      exact this
  have h_log_height_5 : finite_place_log_sum_finite_place_log_height_decomposition S nonvanishing_product_condition_index_type.G = 𝒞.k₁ * finite_place_log_sum_finite_place_log_height_decomposition S (algebraMap L L' (nonvanishing_product_condition_index_type.s / D.s)) +
      finite_place_sup_log_sum S (fun f => aeval (D.lift_to_away_den t y) (𝒞.W f)) :=
    primitive_element_log_additivity hS h_norm_nonzero h_s_upper_bound 𝒞.k₁ fun q hq => by
      have := (h_prim_witness q hq).2.2.2
      rw [trace_decomp_witness] at this
      exact this
  have finite_place_cond_2 : ∀ w : FinitePlace L', w ∉ places_above_primes L' S →
      ∃ q, q.Prime ∧ q ∉ S ∧ (q : 𝓞 L') ∈ w.maximalIdeal.asIdeal := by
    intro w hw
    obtain ⟨q, hq, hqw⟩ := finite_place_has_prime_in_ideal w
    exact ⟨q, hq, fun q_in_set => hw ⟨q, q_in_set, hqw⟩, hqw⟩
  have h_finite_place_module : ∀ w : FinitePlace L', w ∉ places_above_primes L' S →
      w (algebraMap L L' (Polynomial.aeval D.sc_nnreal (Polynomial.derivative (minpoly ℚ D.sc_nnreal)))) = 1 := by
    intro w hw
    obtain ⟨q, hq, q_in_set, hqw⟩ := finite_place_cond_2 w hw
    exact (finite_place_val_eq_one_iff_maximal_ideal_val w _).mpr ((hout.2 q hq q_in_set).1 w.maximalIdeal hqw).1
  have h_val_eq_one_2 : ∀ w : FinitePlace L', w ∉ places_above_primes L' S → w D.G = 1 := by
    intro w hw
    obtain ⟨q, hq, q_in_set, hqw⟩ := finite_place_cond_2 w hw
    exact (finite_place_val_eq_one_iff_maximal_ideal_val w _).mpr ((hout.2 q hq q_in_set).1 w.maximalIdeal hqw).2
  have h_place_not_in_module : ∀ w : FinitePlace L', w ∉ places_above_primes L' S →
      ⨆ i, w (D.lift_to_away_den t y (Sum.inl i)) = 1 := by
    intro w hw
    obtain ⟨q, hq, q_in_set, hqw⟩ := finite_place_cond_2 w hw
    exact sup_finite_place_eq_one_under_congruence (hout.2 q hq q_in_set).2.1 w hqw
  have place_not_in_module : ∀ w : FinitePlace L', w ∉ places_above_primes L' S →
      ⨆ f, w (aeval (D.lift_to_away_den t y) (𝒞.W f)) = 1 := by
    intro w hw
    obtain ⟨q, hq, q_in_set, hqw⟩ := finite_place_cond_2 w hw
    exact sup_finite_place_eq_one_under_congruence (hout.2 q hq q_in_set).2.2.2 w hqw
  have mk_x_ne_zero : (fun i => D.lift_to_away_den t y (Sum.inl i)) ≠ 0 := by
    intro h
    have := congrFun h a₀
    simp [existence_special_eigenvector, hDs, height_of_finite_family_nonneg] at this
  have h_aeval_ne_zero_8 : (fun f => aeval (D.lift_to_away_den t y) (𝒞.W f)) ≠ 0 := by
    intro h
    have := congrFun h f₀
    simp [hW, hDs, hf₀] at this
  have hhx : logHeight (fun i => D.lift_to_away_den t y (Sum.inl i)) = finrank L L' * logHeight t := by
    simp only [existence_special_eigenvector]
    exact log_height_scalar_mul hDs t
  have h_log_height_eval : logHeight (fun f => aeval (D.lift_to_away_den t y) (𝒞.W f)) =
      logHeight (fun f => aeval (𝒞.cone_combined_map t y) (𝒞.W f)) := by
    have : (fun f => aeval (D.lift_to_away_den t y) (𝒞.W f)) =
        (algebraMap L L' D.s ^ 𝒞.k₁) • (fun f => aeval (𝒞.cone_combined_map t y) (𝒞.W f)) := by
      funext f
      rw [hW]
      rfl
    rw [this, logHeight_smul_eq_logHeight _ (pow_ne_zero _ ((map_ne_zero _).mpr hDs))]
  have h_rht_eq := log_height_decomposition_finite_place_log_height_decomposition hS mk_x_ne_zero h_place_not_in_module
  have h_w_decomposition := log_height_decomposition_finite_place_log_height_decomposition hS h_aeval_ne_zero_8 place_not_in_module
  have h_next_component : ∀ (v : InfinitePlace L') (z : L'), v z = ‖v.embedding z‖ :=
    fun v z => (InfinitePlace.norm_embedding_eq v z).symm
  have h_log_sum_bound_3 : -|C₀| * finrank ℚ L' ≤ infinite_place_sup_log_sum (fun i => D.lift_to_away_den t y (Sum.inl i)) :=
    height_lower_bound_infinite_places fun v => by
      obtain ⟨i, hi⟩ := (rep_zero_witness v.embedding).1
      exact ⟨i, by rw [h_next_component]; exact h_exp_mono.trans hi⟩
  have log_sum_bound_3 : infinite_place_sup_log_sum (fun f => aeval (D.lift_to_away_den t y) (𝒞.W f)) ≤
      ∑ v : InfinitePlace L', (v.mult : ℝ) * Real.log (v D.G) + |C₀| * finrank ℚ L' := by
    refine height_upper_bound_infinite_places h_remaining_15 (fun v f => ?_) (fun v => ?_)
    · rw [h_next_component]
      exact ((h_result_20 v.embedding).2 f).trans exp_le_abs
    · obtain ⟨f, hf⟩ := (h_result_20 v.embedding).1
      refine ⟨f, ?_⟩
      have h1 : 0 < v (D.omega t y f) := by
        rw [h_next_component]
        exact lt_of_lt_of_le (Real.exp_pos _) hf
      simp only [table_data.omega, map_div₀] at h1
      by_contra hle
      have h0 : v (aeval (D.lift_to_away_den t y) (𝒞.W f)) = 0 :=
        le_antisymm (not_lt.mp hle) (apply_nonneg _ _)
      rw [h0, zero_div] at h1
      exact lt_irrefl _ h1
  have h_exp_lower_bound : ∀ φ ψ : L →+* ℂ, φ ≠ ψ → Real.exp (-|C₀|) ≤ ‖φ D.sc_nnreal - ψ D.sc_nnreal‖ :=
    fun φ ψ h => h_exp_mono.trans (h_fourth_component φ ψ h)
  have rank_sum_bound_2 : -(finrank ℚ L : ℝ) * |C₀| * finrank ℚ L' ≤ ∑ v : InfinitePlace L', (v.mult : ℝ) *
      Real.log (v (algebraMap L L'
        (Polynomial.aeval D.sc_nnreal (Polynomial.derivative (minpoly ℚ D.sc_nnreal))))) := by
    calc -(finrank ℚ L : ℝ) * |C₀| * finrank ℚ L' =
          ∑ v : InfinitePlace L', (v.mult : ℝ) * (-(finrank ℚ L : ℝ) * |C₀|) := by
          rw [← Finset.sum_mul, aeval_homogeneous_scaling_span_integrality_transcendence]
          ring
      _ ≤ _ := Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left
          (valuation_derivative_separation_bound hB h_bound_51 h_exp_lower_bound v) (Nat.cast_nonneg _)
  have h_prime_log_sum_eq := weighted_prime_log_sum_norm_eq_neg_finite_place_sum hS aux_hypothesis
  rw [formula_as_log_sum hS aux_hypothesis h_finite_place_module, neg_neg] at h_prime_log_sum_eq
  have h_norm_eq_2 := weighted_prime_log_sum_norm_eq_neg_finite_place_sum hS h_remaining_15
  rw [formula_as_log_sum hS h_remaining_15 h_val_eq_one_2, neg_neg] at h_norm_eq_2
  have h_deriv_disc_bound := norm_derivative_discriminant_bound (L' := L') hS h_second_component_12 h_weight_bound
  have h_prime_log_sum := weighted_prime_log_sum_norm_eq_neg_finite_place_sum hS h_s_upper_bound
  have nat_in_lambda := weighted_prime_log_sum_norm_eq_neg_finite_place_sum hS h_norm_nonzero
  have hon := weighted_prime_count_eq_log_of_smooth hS hn hout.1
  have h_prime_count_bound := weighted_prime_count_bound_by_padic_val hS hnS complex_sign_to_zmod2
  have rational_log_expansion := rational_log_ratio_expansion hS (A := (n : ℚ)) (A' := (sc_J_pow_floor : ℚ)) (by exact_mod_cast hn.ne')
    (by exact_mod_cast hnS.ne') (Algebra.norm_ne_zero_iff.mpr aux_hypothesis)
    (Algebra.norm_ne_zero_iff.mpr h_remaining_15) (Algebra.norm_ne_zero_iff.mpr aux_claim)
    (Algebra.norm_ne_zero_iff.mpr h_s_upper_bound) (Algebra.norm_ne_zero_iff.mpr h_norm_nonzero) a' (g * a)
    (-(exponent_formula_gaussian_theta_transformations (𝒞 := 𝒞) g e a)).toNat (exponent_formula_gaussian_theta_transformations (𝒞 := 𝒞) g e a).toNat
  have hX : ratio_quantity D nonvanishing_product_condition_index_type n sc_J_pow_floor g e a a' = (n : ℚ) ^ a' * (Algebra.norm ℚ
      (algebraMap L L' (Polynomial.aeval D.sc_nnreal (Polynomial.derivative (minpoly ℚ D.sc_nnreal)))) *
      Algebra.norm ℚ D.G) ^ (g * a) * Algebra.norm ℚ (algebraMap L L' (nonvanishing_product_condition_index_type.s / D.s)) ^
      (-(exponent_formula_gaussian_theta_transformations (𝒞 := 𝒞) g e a)).toNat / ((sc_J_pow_floor : ℚ) ^ a' * (Algebra.norm ℚ
      (algebraMap L L' (Polynomial.aeval nonvanishing_product_condition_index_type.sc_nnreal (Polynomial.derivative (minpoly ℚ nonvanishing_product_condition_index_type.sc_nnreal)))) *
      Algebra.norm ℚ nonvanishing_product_condition_index_type.G) ^ (g * a) * Algebra.norm ℚ (algebraMap L L' (nonvanishing_product_condition_index_type.s / D.s)) ^
      (exponent_formula_gaussian_theta_transformations (𝒞 := 𝒞) g e a).toNat) := by
    simp only [ratio_quantity, table_data.norm_derivative_power, map_mul]
  rw [← hX] at rational_log_expansion
  have h_log_height_nonneg_4 : ratio_quantity D nonvanishing_product_condition_index_type n sc_J_pow_floor g e a a' ≠ 0 := by
    rw [hX]
    have := (Algebra.norm_ne_zero_iff (R := ℚ)).mpr aux_hypothesis
    have := (Algebra.norm_ne_zero_iff (R := ℚ)).mpr h_remaining_15
    have := (Algebra.norm_ne_zero_iff (R := ℚ)).mpr aux_claim
    have := (Algebra.norm_ne_zero_iff (R := ℚ)).mpr h_s_upper_bound
    have := (Algebra.norm_ne_zero_iff (R := ℚ)).mpr h_norm_nonzero
    have : (n : ℚ) ≠ 0 := by exact_mod_cast hn.ne'
    have : (sc_J_pow_floor : ℚ) ≠ 0 := by exact_mod_cast hnS.ne'
    positivity
  have hu := weighted_prime_log_sum_bounded_by_log_num hS h_log_height_nonneg_4
  have hm : (((-(exponent_formula_gaussian_theta_transformations (𝒞 := 𝒞) g e a)).toNat : ℕ) : ℝ) =
      (((exponent_formula_gaussian_theta_transformations (𝒞 := 𝒞) g e a).toNat : ℕ) : ℝ) - (a * ((e : ℝ) - g * 𝒞.k₁) + 1) := by
    generalize hw : exponent_formula_gaussian_theta_transformations (𝒞 := 𝒞) g e a = w
    have h_partial_choice : (w : ℝ) = a * ((e : ℝ) - g * 𝒞.k₁) + 1 := by
      rw [← hw, exponent_formula_gaussian_theta_transformations]
      push_cast
      ring
    have h := Int.toNat_sub_toNat_neg (-w)
    rw [neg_neg] at h
    have h' : (((-w).toNat : ℕ) : ℝ) - ((w.toNat : ℕ) : ℝ) = -(w : ℝ) := by exact_mod_cast h
    linarith
  rw [hm, Nat.cast_mul, hon, h_prime_log_sum, h_log_height_5, nat_in_lambda, is_homogeneous_3, h_prime_log_sum_eq, h_norm_eq_2] at rational_log_expansion
  refine le_trans ?_ hu
  push_cast
  exact real_inequality_main_estimate (Nat.cast_nonneg a) (Nat.cast_nonneg a') (Nat.cast_nonneg g)
    (Nat.cast_nonneg e) hB hℓ hd₀ hr1 hdr d_prime_le_d d0_le_d hrd rational_log_expansion rank_sum_bound_2 log_sum_bound_3 (h_log_height_eval.symm.trans h_w_decomposition)
    (hhx.symm.trans h_rht_eq) h_log_sum_bound_3 h_prime_count_bound h_deriv_disc_bound


def primitive_recursive_bound_formula (N c₀ : ℕ) : ℕ := (N * N * (N + 1) + N * N + N) * N + (2 * N * N + 1) * c₀

theorem primitive_recursive_bound_formula_proof : Primrec₂ primitive_recursive_bound_formula := by
  have hN : Primrec fun x : ℕ × ℕ => x.1 := Primrec.fst
  have hc : Primrec fun x : ℕ × ℕ => x.2 := Primrec.snd
  have hNN : Primrec fun x : ℕ × ℕ => x.1 * x.1 := Primrec.nat_mul.comp hN hN
  have h1 : Primrec fun x : ℕ × ℕ => x.1 * x.1 * (x.1 + 1) :=
    Primrec.nat_mul.comp hNN (Primrec.nat_add.comp hN (Primrec.const 1))
  have h2 : Primrec fun x : ℕ × ℕ => (x.1 * x.1 * (x.1 + 1) + x.1 * x.1 + x.1) * x.1 :=
    Primrec.nat_mul.comp (Primrec.nat_add.comp (Primrec.nat_add.comp h1 hNN) hN) hN
  have h3 : Primrec fun x : ℕ × ℕ => (2 * x.1 * x.1 + 1) * x.2 :=
    Primrec.nat_mul.comp (Primrec.nat_add.comp
      (Primrec.nat_mul.comp (Primrec.nat_mul.comp (Primrec.const 2) hN) hN) (Primrec.const 1)) hc
  exact Primrec.nat_add.comp h2 h3

private lemma polynomial_log_expression_bounded_by_closed_form {N g e d C₀ c₀ : ℕ} (hg : g ≤ N) (he : e ≤ N)
    (hd : d ≤ N) (hC₀ : C₀ ≤ N) :
    ((g * d * (d + 1) + e * d + d : ℕ) : ℝ) * |(C₀ : ℝ)| +
        ((2 * g * d + 1 : ℕ) : ℝ) * Real.log (c₀ + 1) ≤ primitive_recursive_bound_formula N c₀ := by
  have nonvanishing_log_representation : Real.log ((c₀ : ℝ) + 1) ≤ c₀ := by
    have := Real.log_le_sub_one_of_pos (x := (c₀ : ℝ) + 1) (by positivity)
    linarith
  have h_log_nonneg_20 : 0 ≤ Real.log ((c₀ : ℝ) + 1) :=
    Real.log_nonneg (by have := c₀.cast_nonneg (α := ℝ); linarith)
  have hA : g * d * (d + 1) + e * d + d ≤ N * N * (N + 1) + N * N + N := by gcongr
  have hB : 2 * g * d + 1 ≤ 2 * N * N + 1 := by gcongr
  have hA' : ((g * d * (d + 1) + e * d + d : ℕ) : ℝ) ≤ ((N * N * (N + 1) + N * N + N : ℕ) : ℝ) := by
    exact_mod_cast hA
  have hB' : ((2 * g * d + 1 : ℕ) : ℝ) ≤ ((2 * N * N + 1 : ℕ) : ℝ) := by exact_mod_cast hB
  have hC' : (C₀ : ℝ) ≤ N := by exact_mod_cast hC₀
  rw [abs_of_nonneg (Nat.cast_nonneg C₀)]
  unfold primitive_recursive_bound_formula
  push_cast at hA' hB' ⊢
  have h1 := mul_le_mul hA' hC' (Nat.cast_nonneg _) (by positivity)
  have h2 := mul_le_mul hB' nonvanishing_log_representation h_log_nonneg_20 (by positivity)
  linarith

theorem exists_computable_bound_two_args_v2_gaussian_theta_transformations_3 : exists_computable_bound_two_args_v2_gaussian_theta_transformations_2 := by
  refine ⟨primitive_recursive_bound_formula, primitive_recursive_bound_formula_proof.to_comp, ?_⟩
  intro 𝒞 N g e d K C₀ c₀ a₀ α _ hg he hd _ hC₀ a a' _ L L' _ _ _ _ _ t y D nonvanishing_product_condition_index_type n sc_J_pow_floor S cone_satisfaction_2 hD
    h_param_power_bound hS hout hn h_last_hyp_3 hprim hnS complex_sign_to_zmod2
  refine le_trans ?_ (height_lower_bound_number_field_gaussian_theta_transformations 𝒞 g e d K C₀ c₀ a₀ α a a' L L' t y D nonvanishing_product_condition_index_type n sc_J_pow_floor S cone_satisfaction_2
    hD h_param_power_bound hS hout hn h_last_hyp_3 hprim hnS complex_sign_to_zmod2)
  have hle := polynomial_log_expression_bounded_by_closed_form (c₀ := c₀) hg he hd hC₀
  have hpos : (0 : ℝ) ≤ a + a' + 1 := by positivity
  have := mul_le_mul_of_nonneg_right hle hpos
  linarith

end bounded_height_framework.gaussian_theta_transformations
