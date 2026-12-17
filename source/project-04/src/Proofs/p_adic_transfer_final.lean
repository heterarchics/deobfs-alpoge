module
public import Proofs.number_field_height_bounds

@[expose] public section

noncomputable section
namespace bounded_height_framework.V.number_field_p_adic_transfer
open MvPolynomial NumberField Module diophantine_approximation_height_bounds bounded_height_framework.height_bound_implications.all_naturals_are_units Height
open bounded_height_framework.number_field_data (log_house discr_log_bound_height_bound_monomial_system)

open finsupp_weight_filtration in
theorem final_implication_to_main_result_number_field_p_adic_transfer_2 : final_implication_to_main_result_number_field_p_adic_transfer_3 := by
  intro f_is_additive substitution_preserves_bounded_height merge labeled_polynomial_extension input denominator h_denom_nonzero
  intro γ σ ν ζ φ _ _ _ _ _ 𝒜 I n k e d hW hn h_coeff_7 h_bound_72 δ hδ C0
  classical
  obtain ⟨den, cof, num, hpres⟩ := labeled_polynomial_extension γ (σ ⊕ ν) ζ φ 𝒜 (n * k) e hW
  obtain ⟨k', hk'⟩ := input γ σ ν ζ φ 𝒜 n k e den cof num hn hW hpres
  choose block_count_matrix poly_split_bound h_det_eq using fun f i => poly_mv_poly_split_eval_height_bound (𝒜.z f i)
  choose h_poly_split_bound h_poly_split_bound_2 height_bound_witness_2 using fun f => poly_mv_poly_split_eval_height_bound (𝒜.β f)
  obtain ⟨wronskian_integrality_conditions, h_split_eval_height, hAD⟩ := mv_poly_split_eval_height_bound 𝒜.D
  have h_sum_nonneg_3 : 0 ≤ ∑ f, ∑ i, block_count_matrix f i := Finset.sum_nonneg fun f _ => Finset.sum_nonneg fun i _ => poly_split_bound f i
  have sum_nonneg_5 : 0 ≤ ∑ f, h_poly_split_bound f := Finset.sum_nonneg fun f _ => h_poly_split_bound_2 f
  obtain ⟨index_type_2, h_shifted_threshold⟩ : ∃ index_type_2 : ℝ, index_type_2 = (∑ f, ∑ i, block_count_matrix f i + ∑ f, h_poly_split_bound f + wronskian_integrality_conditions) * (|C0| + 2) := ⟨_, rfl⟩
  obtain ⟨dimension_parameters, mem_adjoin_inverse_eval⟩ := merge ζ φ d (n * k) index_type_2
  obtain ⟨km, final_assembly_result⟩ : ∃ km : ℕ, km = max k' (max (k + 1) (max dimension_parameters (max ⌈2 * d * Fintype.card (σ ⊕ ν) * |C0|⌉₊
      (max (d * Fintype.card γ) ⌈2 / δ⌉₊)))) := ⟨_, rfl⟩
  have hkk' : k' ≤ km := by omega
  have degree_le_x : k + 1 ≤ km := by omega
  have km_pos : 0 < km := by omega
  have transition_bound : (dimension_parameters : ℝ) ≤ km := by exact_mod_cast (show dimension_parameters ≤ km by omega)
  have h_det_ne_zero_5 : 2 * d * Fintype.card (σ ⊕ ν) * |C0| ≤ (km : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast (show ⌈2 * d * Fintype.card (σ ⊕ ν) * |C0|⌉₊ ≤ km by omega))
  have card_plus_two_le_km : (d : ℝ) * Fintype.card γ ≤ km := by exact_mod_cast (show d * Fintype.card γ ≤ km by omega)
  have h_k_delta_bound : 2 / δ ≤ (km : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast (show ⌈2 / δ⌉₊ ≤ km by omega))
  have h_km_pos : (0 : ℝ) < km := by exact_mod_cast km_pos
  have h_inv_km_le : 1 / (km : ℝ) ≤ δ / 2 := by
    rw [div_le_div_iff₀ h_km_pos two_pos]
    have := (div_le_iff₀ hδ).mp h_k_delta_bound
    linarith
  intro r hr
  obtain ⟨h_main_result_7, rho_le_bound, h_polynomial_bound⟩ := substitution_preserves_bounded_height (Option γ) (independent_pair_structure (σ ⊕ ν) φ) (non_indep_bounded_is_small ζ φ) (Option σ) den num
    independent_pair_structure.embed_option_sigma (.inr (.inr 0)) n km d e hn km_pos r hr
  obtain ⟨product_triple_homomorphism, h_delta_bound_4⟩ : ∃ product_triple_homomorphism : ℝ,
      product_triple_homomorphism = min 1 (min (h_main_result_7 / (2 * d * Fintype.card γ + 1)) (δ / (2 * (d + 1) * dimension_parameters + 1))) := ⟨_, rfl⟩
  have h_pos_5 : 0 < product_triple_homomorphism := by rw [h_delta_bound_4]; positivity
  have h_product_le_one : product_triple_homomorphism ≤ 1 := by rw [h_delta_bound_4]; exact min_le_left _ _
  have hom_bound : product_triple_homomorphism ≤ h_main_result_7 / (2 * d * Fintype.card γ + 1) := by
    rw [h_delta_bound_4]; exact (min_le_right _ _).trans (min_le_left _ _)
  have triple_hom_le_delta : product_triple_homomorphism ≤ δ / (2 * (d + 1) * dimension_parameters + 1) := by
    rw [h_delta_bound_4]; exact (min_le_right _ _).trans (min_le_right _ _)
  have h_card_product_bound : 2 * d * Fintype.card γ * product_triple_homomorphism ≤ h_main_result_7 := by
    have := (le_div_iff₀ (by positivity)).mp hom_bound
    linear_combination this + h_pos_5.le
  have h_delta_le_rho_delta : ((d : ℝ) + 1) * dimension_parameters * product_triple_homomorphism ≤ δ / 2 := by
    have := (le_div_iff₀ (by positivity)).mp triple_hom_le_delta
    linear_combination this / 2 + h_pos_5.le / 2
  refine ⟨product_triple_homomorphism, h_pos_5, ?_⟩
  intro F _ _ hd J c t ϑ a b hdisc hI hc h_norm_sq_nonneg h_threshold_pos hD bounded_integral_power_and_root hβ hfin hinf horder
  have ball_weighted_finsupp : discr_log_bound_height_bound_monomial_system F ≤ product_triple_homomorphism * J := hdisc
  have h_discr_bound : 1 ≤ discr_log_bound_height_bound_monomial_system F := (f_is_additive F).1
  have j_squared_eq_neg_one : 0 < J := by
    by_contra h
    have : product_triple_homomorphism * J ≤ 0 := mul_nonpos_of_nonneg_of_nonpos h_pos_5.le (not_lt.mp h)
    linarith
  have hJ1 : 1 ≤ J := by
    have := mul_le_of_le_one_left j_squared_eq_neg_one.le h_product_le_one
    linarith
  have h_discr_log_le_j : discr_log_bound_height_bound_monomial_system F ≤ J := ball_weighted_finsupp.trans (mul_le_of_le_one_left j_squared_eq_neg_one.le h_product_le_one)
  have log_house_nonneg_2 : ∀ x : 𝓞 F, 0 ≤ log_house x := fun x => ((f_is_additive F).2 x 0).2.2.2.1
  have h_log_house_eq : ∀ m : ℤ, log_house (m : 𝓞 F) = iterate_F_R m := fun m => ((f_is_additive F).2 0 0).2.2.2.2.2.2.2.2.2 m
  have hdR : (finrank ℚ F : ℝ) = d := by rw [hd]
  have inj := IsFractionRing.injective (𝓞 F) F
  obtain ⟨L, hL⟩ : ∃ L : ℝ, L = (|C0| + 1) * J := ⟨_, rfl⟩
  have l_pos : 0 ≤ L := by rw [hL]; positivity
  have complexification_tensor_lift : L + 1 ≤ (|C0| + 2) * J := by rw [hL]; linear_combination hJ1
  have supported_by_k : ∀ g, ht (c g) ≤ L := fun g => (hc g).trans (by
    rw [hL]; exact mul_le_mul_of_nonneg_right (by linarith [abs_nonneg C0]) j_squared_eq_neg_one.le)
  have h_nonneg_prod_3 : C0 * J ≤ |C0| * J := mul_le_mul_of_nonneg_right (le_abs_self C0) j_squared_eq_neg_one.le
  have orbit_separation : |C0| * J ≤ L := by rw [hL]; linear_combination j_squared_eq_neg_one.le
  have h_intro_33 : ∀ l, ht (t l) ≤ L := fun l => ((h_norm_sq_nonneg l).trans h_nonneg_prod_3).trans orbit_separation
  have ht_bound_2 : ht ϑ ≤ L := (h_threshold_pos.trans h_nonneg_prod_3).trans orbit_separation
  have h_derivative_extension := hAD F c t L l_pos supported_by_k h_intro_33
  have h_det_norm_lower_bound : ∀ A : ℝ, 0 ≤ A → A ≤ ∑ f, ∑ i, block_count_matrix f i + ∑ f, h_poly_split_bound f → (A + wronskian_integrality_conditions) * (L + 1) ≤ index_type_2 * J := by
    intro A h_poly_coeff_nonneg hA
    rw [h_shifted_threshold]
    calc (A + wronskian_integrality_conditions) * (L + 1) ≤ (∑ f, ∑ i, block_count_matrix f i + ∑ f, h_poly_split_bound f + wronskian_integrality_conditions) * ((|C0| + 2) * J) :=
          mul_le_mul (by linarith) complexification_tensor_lift (by linarith) (by positivity)
      _ = _ := by ring
  have hz : ∀ f i, ht (poly_eval_via_split_hom c t ϑ (𝒜.z f i) / ring_hom_from_pq c t 𝒜.D) ≤ index_type_2 * J := by
    intro f i
    have h1 := h_det_eq f i F c t ϑ L l_pos supported_by_k h_intro_33 ht_bound_2
    have h2 := ht_div_le (poly_eval_via_split_hom c t ϑ (𝒜.z f i)) (ring_hom_from_pq c t 𝒜.D)
    have h3 : block_count_matrix f i ≤ ∑ f, ∑ i, block_count_matrix f i :=
      (Finset.single_le_sum (fun i _ => poly_split_bound f i) (Finset.mem_univ i)).trans
        (Finset.single_le_sum (f := fun f => ∑ i, block_count_matrix f i) (fun f _ => Finset.sum_nonneg fun i _ => poly_split_bound f i)
          (Finset.mem_univ f))
    have h4 := h_det_norm_lower_bound (block_count_matrix f i) (poly_split_bound f i) (by linarith)
    linear_combination h2 + h1 + h_derivative_extension + h4
  have h_bound_28 : ∀ f, poly_eval_via_split_hom c t ϑ (𝒜.β f) / ring_hom_from_pq c t 𝒜.D ≠ 0 ∧
      ht (poly_eval_via_split_hom c t ϑ (𝒜.β f) / ring_hom_from_pq c t 𝒜.D) ≤ index_type_2 * J := by
    intro f
    refine ⟨div_ne_zero (hβ f) hD, ?_⟩
    have h1 := height_bound_witness_2 f F c t ϑ L l_pos supported_by_k h_intro_33 ht_bound_2
    have h2 := ht_div_le (poly_eval_via_split_hom c t ϑ (𝒜.β f)) (ring_hom_from_pq c t 𝒜.D)
    have h3 : h_poly_split_bound f ≤ ∑ f, h_poly_split_bound f := Finset.single_le_sum (fun f _ => h_poly_split_bound_2 f) (Finset.mem_univ f)
    have h4 := h_det_norm_lower_bound (h_poly_split_bound f) (h_poly_split_bound_2 f) (by linarith)
    linear_combination h2 + h1 + h_derivative_extension + h4
  obtain ⟨star_direction_dichotomy, point_y_coordinate, denominator_bound_2, denominator_bound, hyc⟩ := denominator F γ c
  obtain ⟨prime_ideal_with_homogeneous_conditions, opaque_satisfies_relation_at_tau, h_denominator_rel, h_denominator_prop, specialization_transfer_preservation_polynomial_evaluation_and_n⟩ := denominator F (σ ⊕ ν) t
  have hSc : ∑ g, ht (c g) ≤ Fintype.card γ * (product_triple_homomorphism * J) :=
    calc ∑ g, ht (c g) ≤ ∑ _g : γ, product_triple_homomorphism * J := Finset.sum_le_sum fun g _ => hc g
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hSt : ∑ l, ht (t l) ≤ Fintype.card (σ ⊕ ν) * (|C0| * J) :=
    calc ∑ l, ht (t l) ≤ ∑ _l : σ ⊕ ν, |C0| * J := Finset.sum_le_sum fun l _ => (h_norm_sq_nonneg l).trans h_nonneg_prod_3
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have h_log_bound_15 : Real.log star_direction_dichotomy ≤ d * (Fintype.card γ * (product_triple_homomorphism * J)) := by
    rw [← hdR]; exact denominator_bound.trans (mul_le_mul_of_nonneg_left hSc (Nat.cast_nonneg _))
  have mem_hypothesis : ∀ g, log_house (point_y_coordinate g) ≤ 2 * d * (Fintype.card γ * (product_triple_homomorphism * J)) := fun g => by
    rw [← hdR]; exact (hyc g).2.trans (mul_le_mul_of_nonneg_left hSc (by positivity))
  have log_prime_ideal_bound : Real.log prime_ideal_with_homogeneous_conditions ≤ d * (Fintype.card (σ ⊕ ν) * (|C0| * J)) := by
    rw [← hdR]; exact h_denominator_prop.trans (mul_le_mul_of_nonneg_left hSt (Nat.cast_nonneg _))
  have h_log_house_bound_9 : ∀ l, log_house (opaque_satisfies_relation_at_tau l) ≤ 2 * d * (Fintype.card (σ ⊕ ν) * (|C0| * J)) := fun l => by
    rw [← hdR]; exact (specialization_transfer_preservation_polynomial_evaluation_and_n l).2.trans (mul_le_mul_of_nonneg_left hSt (by positivity))
  have log_house_eq_log : log_house (star_direction_dichotomy : 𝓞 F) = Real.log star_direction_dichotomy := by
    rw [← nat_cast_eq_log star_direction_dichotomy denominator_bound_2, ← h_log_house_eq]; norm_cast
  have log_house_eq : log_house (prime_ideal_with_homogeneous_conditions : 𝓞 F) = Real.log prime_ideal_with_homogeneous_conditions := by
    rw [← nat_cast_eq_log prime_ideal_with_homogeneous_conditions h_denominator_rel, ← h_log_house_eq]; norm_cast
  have h_card_bound_27 : 2 * d * (Fintype.card (σ ⊕ ν) * (|C0| * J)) ≤ km * J := by
    have := mul_le_mul_of_nonneg_right h_det_ne_zero_5 j_squared_eq_neg_one.le
    linarith
  obtain ⟨nn, ww, coordinate_map_span_integrality_transcendence, gg, U, M, μ, h_main_11, obtain_second_component_2, norm_sq_bound_2, hyg, h_15, fiber_product, h_bound_39, obtain_witness, omega1_relation, h_last_13, obtain_component_2, hS0, fiber_product_construction, hnorm⟩ :=
    mem_adjoin_inverse_eval F hd J (fun f i => poly_eval_via_split_hom c t ϑ (𝒜.z f i) / ring_hom_from_pq c t 𝒜.D)
      (fun f => poly_eval_via_split_hom c t ϑ (𝒜.β f) / ring_hom_from_pq c t 𝒜.D) a b h_discr_log_le_j hz h_bound_28 hfin hinf
  obtain ⟨pair_zero_eq_encode_decode_state, -, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero hS0
  have h_nonneg_6 : 0 ≤ h_main_11 := (log_house_nonneg_2 _).trans (norm_sq_bound_2 pair_zero_eq_encode_decode_state true).2.1
  have h_sum_nonneg_6 : 0 ≤ obtain_second_component_2 := (log_house_nonneg_2 _).trans (hyg pair_zero_eq_encode_decode_state).1
  let x : independent_pair_structure (σ ⊕ ν) φ → 𝓞 F := Sum.elim (fun o => o.elim (prime_ideal_with_homogeneous_conditions : 𝓞 F) opaque_satisfies_relation_at_tau)
    (Sum.elim (fun q => if q.2 = 2 then coordinate_map_span_integrality_transcendence q.1 else if q.2 = 3 then gg q.1 else nn q.1 (decide (q.2 = 1)))
      (fun j => if j = 0 then U else M))
  let w' : non_indep_bounded_is_small ζ φ → 𝓞 F := fun o => o.elim μ fun q => ww q.1 q.2.1 q.2.2
  let off_diagonal_block : independent_pair_structure (σ ⊕ ν) φ ⊕ non_indep_bounded_is_small ζ φ → 𝓞 F := Sum.elim x w'
  let c' : Option γ → 𝓞 F := fun o => o.elim (star_direction_dichotomy : 𝓞 F) point_y_coordinate
  let τ : independent_pair_structure (σ ⊕ ν) φ ⊕ non_indep_bounded_is_small ζ φ → ℝ := Sum.elim
    (Sum.elim (fun _ => (km : ℝ))
      (Sum.elim (fun q => if q.2 = 2 then obtain_second_component_2 / J else if q.2 = 3 then (km : ℝ) else h_main_11 / J)
        (fun j => if j = 0 then (km : ℝ) else log_house M / J)))
    (fun o => o.elim (km : ℝ) fun _ => h_main_11 / J)
  have hxd : ∀ f s, x (independent_pair_structure.mk_n_pair f s) = nn f s := by intro f s; cases s <;> rfl
  have hx2 : ∀ f, x (.inr (.inl (f, 2))) = coordinate_map_span_integrality_transcendence f := fun f => rfl
  have hx3 : ∀ f, x (.inr (.inl (f, 3))) = gg f := fun f => rfl
  have hP := (hpres F (fun o => algebraMap (𝓞 F) F (c' o)) (fun v => algebraMap (𝓞 F) F (x v))).2 c t ϑ
    (fun g => by
      show algebraMap (𝓞 F) F (point_y_coordinate g) = algebraMap (𝓞 F) F (star_direction_dichotomy : 𝓞 F) * c g
      rw [map_natCast]; exact (hyc g).1)
    (fun l => by
      show algebraMap (𝓞 F) F (opaque_satisfies_relation_at_tau l) = algebraMap (𝓞 F) F (prime_ideal_with_homogeneous_conditions : 𝓞 F) * t l
      rw [map_natCast]; exact (specialization_transfer_preservation_polynomial_evaluation_and_n l).1) bounded_integral_power_and_root
  dsimp only at hP
  obtain ⟨h_first_component_3, -, h_p_witness⟩ := hP
  have h_tau := fun j s => bilinear_form_expansion_height_multivariate_poly_evaluation_bounds (n * k) (fun v => algebraMap (𝓞 F) F (x v)) (ring_hom_from_pq c t 𝒜.D)
    (fun f => poly_eval_via_split_hom c t ϑ (𝒜.β f)) hD hβ j s
  have hS : ∑ f, algebraMap (𝓞 F) F (x (.inr (.inl (f, 2)))) * algebraMap (𝓞 F) F (x (independent_pair_structure.mk_n_pair f true)) ^ (n * k)
      / (poly_eval_via_split_hom c t ϑ (𝒜.β f) / ring_hom_from_pq c t 𝒜.D) =
      ∑ f, (coordinate_map_span_integrality_transcendence f : F) * nn f true ^ (n * k) / (poly_eval_via_split_hom c t ϑ (𝒜.β f) / ring_hom_from_pq c t 𝒜.D) := by
    simp only [hx2, hxd]
    try rfl
  have det_diophantine : ∑ f, algebraMap (𝓞 F) F (x (.inr (.inl (f, 3)))) * algebraMap (𝓞 F) F (x (independent_pair_structure.mk_n_pair f false)) ^ (n * k)
      / (poly_eval_via_split_hom c t ϑ (𝒜.β f) / ring_hom_from_pq c t 𝒜.D) =
      ∑ f, (gg f : F) * nn f false ^ (n * k) / (poly_eval_via_split_hom c t ϑ (𝒜.β f) / ring_hom_from_pq c t 𝒜.D) := by
    simp only [hx3, hxd]
    try rfl
  have H_product_rule : ∏ f, poly_eval_via_split_hom c t ϑ (𝒜.β f) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun f _ => hβ f
  have kernel_nonzero : ∀ {u : 𝓞 F}, u ≠ 0 → algebraMap (𝓞 F) F u ≠ 0 := fun hu h => hu (inj (by rw [h, map_zero]))
  have hunit : IsUnit (ring_hom_from_pq (fun o => algebraMap (𝓞 F) F (c' o)) (fun v => algebraMap (𝓞 F) F (x v)) den) := by
    refine h_first_component_3.mpr ⟨?_, ?_, isUnit_iff_ne_zero.mpr hD, fun f => isUnit_iff_ne_zero.mpr (hβ f), ?_, ?_, ?_⟩
    · exact isUnit_iff_ne_zero.mpr (kernel_nonzero (Nat.cast_ne_zero.mpr denominator_bound_2.ne'))
    · exact isUnit_iff_ne_zero.mpr (kernel_nonzero (Nat.cast_ne_zero.mpr h_denominator_rel.ne'))
    · intro f s
      rw [hxd]
      exact isUnit_iff_ne_zero.mpr (kernel_nonzero (norm_sq_bound_2 f s).1)
    · intro j
      fin_cases j
      · exact isUnit_iff_ne_zero.mpr (kernel_nonzero h_bound_39)
      · exact isUnit_iff_ne_zero.mpr (kernel_nonzero omega1_relation)
    · rw [h_tau, hS]
      exact isUnit_iff_ne_zero.mpr (mul_ne_zero H_product_rule hS0)
  have hden : algebraMap (𝓞 F) F (ring_hom_from_pq c' x den) =
      ring_hom_from_pq (fun o => algebraMap (𝓞 F) F (c' o)) (fun v => algebraMap (𝓞 F) F (x v)) den := split_eval_commutes_algebra_map _ _ _
  have hrel := (h_p_witness hunit (fun l => algebraMap (𝓞 F) F (w' l))).mpr ⟨fun f s i => by
      show ring_hom_from_pq c t 𝒜.D * algebraMap (𝓞 F) F (ww f s i) = _
      have hw : algebraMap (𝓞 F) F (ww f s i) = algebraMap (𝓞 F) F (nn f s) *
          (poly_eval_via_split_hom c t ϑ (𝒜.z f i) / ring_hom_from_pq c t 𝒜.D) := ((norm_sq_bound_2 f s).2.2 i).1
      rw [hxd, hw]
      field_simp, by
      rw [h_tau, h_tau, hS, det_diophantine]
      show algebraMap (𝓞 F) F M * _ = algebraMap (𝓞 F) F U * (_ + algebraMap (𝓞 F) F μ * _)
      linear_combination (∏ f, poly_eval_via_split_hom c t ϑ (𝒜.β f)) * fiber_product_construction⟩
  have h_seminorm_le : (dimension_parameters : ℝ) * J ≤ km * J := mul_le_mul_of_nonneg_right transition_bound j_squared_eq_neg_one.le
  have h_extra_11 : 2 * ((d : ℝ) * (Fintype.card γ * (product_triple_homomorphism * J))) ≤ h_main_result_7 * J := by
    have := mul_le_mul_of_nonneg_right h_card_product_bound j_squared_eq_neg_one.le
    linear_combination this
  have h_nonneg_product_11 : 0 ≤ (d : ℝ) * (Fintype.card γ * (product_triple_homomorphism * J)) := by positivity
  have hpost : 0 ≤ (d : ℝ) * (Fintype.card (σ ⊕ ν) * (|C0| * J)) := by positivity
  have existence_special_eigenvector : number_field_data_structure_number_field_p_adic_transfer_2 den num km h_main_result_7 J c' off_diagonal_block τ (star_direction_dichotomy : ℤ) := by
    refine ⟨ball_weighted_finsupp.trans (mul_le_mul_of_nonneg_right ?_ j_squared_eq_neg_one.le), ?_, ?_, ?_, ?_, ?_⟩
    · have : product_triple_homomorphism ≤ h_main_result_7 := hom_bound.trans (div_le_self rho_le_bound.le (by linarith [show (0 : ℝ) ≤ 2 * d * Fintype.card γ by positivity]))
      exact this
    · intro o
      cases o with
      | none =>
        show log_house (star_direction_dichotomy : 𝓞 F) ≤ h_main_result_7 * J
        rw [log_house_eq_log]
        linear_combination h_log_bound_15 + h_nonneg_product_11 + h_extra_11
      | some g =>
        show log_house (point_y_coordinate g) ≤ h_main_result_7 * J
        linear_combination mem_hypothesis g + h_extra_11
    · rintro ((o | ⟨f, j⟩ | j) | o)
      · cases o with
        | none =>
          refine ⟨?_, le_rfl⟩
          show log_house (prime_ideal_with_homogeneous_conditions : 𝓞 F) ≤ km * J
          rw [log_house_eq]
          linear_combination log_prime_ideal_bound + hpost + h_card_bound_27
        | some l =>
          exact ⟨(h_log_house_bound_9 l).trans h_card_bound_27, le_rfl⟩
      · fin_cases j
        · refine ⟨?_, ?_⟩
          · show log_house (nn f false) ≤ h_main_11 / J * J
            rw [div_mul_cancel₀ _ j_squared_eq_neg_one.ne']; exact (norm_sq_bound_2 f false).2.1
          · show h_main_11 / J ≤ km
            rw [div_le_iff₀ j_squared_eq_neg_one]; exact h_15.trans h_seminorm_le
        · refine ⟨?_, ?_⟩
          · show log_house (nn f true) ≤ h_main_11 / J * J
            rw [div_mul_cancel₀ _ j_squared_eq_neg_one.ne']; exact (norm_sq_bound_2 f true).2.1
          · show h_main_11 / J ≤ km
            rw [div_le_iff₀ j_squared_eq_neg_one]; exact h_15.trans h_seminorm_le
        · refine ⟨?_, ?_⟩
          · show log_house (coordinate_map_span_integrality_transcendence f) ≤ obtain_second_component_2 / J * J
            rw [div_mul_cancel₀ _ j_squared_eq_neg_one.ne']; exact (hyg f).1
          · show obtain_second_component_2 / J ≤ km
            rw [div_le_iff₀ j_squared_eq_neg_one]; exact fiber_product.trans h_seminorm_le
        · refine ⟨?_, le_rfl⟩
          show log_house (gg f) ≤ km * J
          exact (hyg f).2.trans h_seminorm_le
      · fin_cases j
        · refine ⟨?_, le_rfl⟩
          show log_house U ≤ km * J
          exact obtain_witness.trans h_seminorm_le
        · refine ⟨?_, ?_⟩
          · show log_house M ≤ log_house M / J * J
            rw [div_mul_cancel₀ _ j_squared_eq_neg_one.ne']
          · show log_house M / J ≤ km
            rw [div_le_iff₀ j_squared_eq_neg_one]
            exact (h_last_13.trans (mul_le_mul_of_nonneg_left h_discr_log_le_j (Nat.cast_nonneg dimension_parameters))).trans h_seminorm_le
      · cases o with
        | none =>
          refine ⟨?_, le_rfl⟩
          show log_house μ ≤ km * J
          exact obtain_component_2.trans h_seminorm_le
        | some q =>
          obtain ⟨f, s, i⟩ := q
          refine ⟨?_, ?_⟩
          · show log_house (ww f s i) ≤ h_main_11 / J * J
            rw [div_mul_cancel₀ _ j_squared_eq_neg_one.ne']; exact ((norm_sq_bound_2 f s).2.2 i).2
          · show h_main_11 / J ≤ km
            rw [div_le_iff₀ j_squared_eq_neg_one]; exact h_15.trans h_seminorm_le
    · intro h0
      have k_nonneg : ring_hom_from_pq c' x den = 0 := h0
      exact hunit.ne_zero (by rw [← hden, k_nonneg, map_zero])
    · intro l
      show ring_hom_from_pq c' x den * w' l = ring_hom_from_pq c' x (num l)
      apply inj
      rw [map_mul, hden, split_eval_commutes_algebra_map]
      exact hrel l
    · refine ⟨Nat.cast_ne_zero.mpr denominator_bound_2.ne', ?_⟩
      rw [nat_cast_eq_log star_direction_dichotomy denominator_bound_2]
      have h1 := mul_le_mul_of_nonneg_left (mul_le_of_le_one_left j_squared_eq_neg_one.le h_product_le_one)
        (by positivity : (0 : ℝ) ≤ d * Fintype.card γ)
      have h2 := mul_le_mul_of_nonneg_right card_plus_two_le_km j_squared_eq_neg_one.le
      linear_combination h_log_bound_15 + h1 + h2
  have log_sum_bound_2 : 0 ≤ log_house M / J + obtain_second_component_2 / J + ((n * k : ℕ) : ℝ) * (h_main_11 / J) := by
    have := log_house_nonneg_2 M
    positivity
  have h_log_bound_19 : ((d : ℝ) * (log_house M / J + obtain_second_component_2 / J + ((n * k : ℕ) : ℝ) * (h_main_11 / J)) + 1 / km) * J ≤
      iterate_F_R (Algebra.norm ℤ (off_diagonal_block (.inl (.inr (.inr 0))))) := by
    show _ ≤ iterate_F_R (Algebra.norm ℤ U)
    have expand : ((d : ℝ) * (log_house M / J + obtain_second_component_2 / J + ((n * k : ℕ) : ℝ) * (h_main_11 / J)) + 1 / km) * J =
        d * log_house M + d * (obtain_second_component_2 + ((n * k : ℕ) : ℝ) * h_main_11) + 1 / km * J := by
      field_simp
      ring
    rw [expand]
    have h_a : (d : ℝ) * log_house M ≤ d * (dimension_parameters * discr_log_bound_height_bound_monomial_system F) := mul_le_mul_of_nonneg_left h_last_13 (Nat.cast_nonneg d)
    have h_seminorm_bound : ((d : ℝ) + 1) * dimension_parameters * discr_log_bound_height_bound_monomial_system F ≤ ((d : ℝ) + 1) * dimension_parameters * (product_triple_homomorphism * J) :=
      mul_le_mul_of_nonneg_left ball_weighted_finsupp (by positivity)
    have h_c : ((d : ℝ) + 1) * dimension_parameters * product_triple_homomorphism * J ≤ δ / 2 * J := mul_le_mul_of_nonneg_right h_delta_le_rho_delta j_squared_eq_neg_one.le
    have h_e : 1 / (km : ℝ) * J ≤ δ / 2 * J := mul_le_mul_of_nonneg_right h_inv_km_le j_squared_eq_neg_one.le
    linear_combination hnorm + horder + h_a + h_seminorm_bound + h_c + h_e
  have weighted_monomial_function : ∀ (p : ℕ) [Fact p.Prime], km < p → ¬ (p : ℤ) ∣ (star_direction_dichotomy : ℤ) → ∀ s : 𝓞 F →+* WittVector p (entropy_decomposition_determinant.probabilistic_independence_bounds.alg_closure p),
      decomposition_data_divisor_weight_renamings p _ n (specialize (s ∘ c') den) (fun l => specialize (s ∘ c') (num l)) independent_pair_structure.embed_option_sigma (.inr (.inr 0)) τ
        (log_house M / J + obtain_second_component_2 / J + ((n * k : ℕ) : ℝ) * (h_main_11 / J)) e km := by
    intro p _ hp h_prime_contains s
    have not_dvd : ¬ p ∣ star_direction_dichotomy := fun h => h_prime_contains (Int.natCast_dvd_natCast.mpr h)
    have hsN : IsUnit (s (star_direction_dichotomy : 𝓞 F)) := by
      rw [map_natCast]
      apply WittVector.isUnit_of_coeff_zero_ne_zero
      have h1 : (star_direction_dichotomy : WittVector p (entropy_decomposition_determinant.probabilistic_independence_bounds.alg_closure p)).coeff 0 =
          WittVector.constantCoeff (star_direction_dichotomy : WittVector p (entropy_decomposition_determinant.probabilistic_independence_bounds.alg_closure p)) := rfl
      rw [h1, map_natCast]
      exact fun h0 => not_dvd ((CharP.cast_eq_zero_iff (entropy_decomposition_determinant.probabilistic_independence_bounds.alg_closure p) p star_direction_dichotomy).mp h0)
    have hu : s (star_direction_dichotomy : 𝓞 F) * ↑hsN.unit⁻¹ = 1 := hsN.mul_val_inv
    have h_t_mem_invariant := ideal_scaling_preservation hI star_direction_dichotomy point_y_coordinate (fun g => (hyc g).1) s _ hu
    obtain ⟨m, Q, A, R, h, height_bound_with_discriminant_height_and_lattice_definitions, h_middle, h_extra_61, hQ⟩ := h_bound_72 p (by omega) _ h_t_mem_invariant
    have s_comp_c_eq : ∀ g, (s ∘ c') (some g) = (s ∘ c') none * (↑hsN.unit⁻¹ * s (point_y_coordinate g)) := fun g => by
      show s (point_y_coordinate g) = s (star_direction_dichotomy : 𝓞 F) * (↑hsN.unit⁻¹ * s (point_y_coordinate g))
      rw [← mul_assoc, hu, one_mul]
    have hτ : ∀ f, τ (.inl (independent_pair_structure.mk_n_pair f true)) ≤ h_main_11 / J ∧ τ (.inl (.inr (.inl (f, 2)))) ≤ obtain_second_component_2 / J ∧
        ∀ i, τ (.inr (some (f, true, i))) ≤ h_main_11 / J := fun f => ⟨le_of_eq rfl, le_of_eq rfl, fun i => le_of_eq rfl⟩
    exact hk' p (s ∘ c') _ s_comp_c_eq m Q A R h height_bound_with_discriminant_height_and_lattice_definitions h_middle h_extra_61 hQ τ (h_main_11 / J) (obtain_second_component_2 / J) (div_nonneg h_nonneg_6 j_squared_eq_neg_one.le) hτ km hkk'
  have group_convolution_form := h_polynomial_bound F hd J _ c' off_diagonal_block τ (star_direction_dichotomy : ℤ) existence_special_eigenvector log_sum_bound_2 h_log_bound_19 weighted_monomial_function
  exact diophantine_approximation_transfer_height_multivariate_poly_evaluation_bounds f_is_additive _ (prime_ideal_with_homogeneous_conditions : 𝓞 F) (Nat.cast_ne_zero.mpr h_denominator_rel.ne') (fun l => opaque_satisfies_relation_at_tau (.inl l))
    (fun l => t (.inl l)) rfl (fun l => rfl) (fun l => by rw [map_natCast]; exact (specialization_transfer_preservation_polynomial_evaluation_and_n (.inl l)).1) group_convolution_form

end bounded_height_framework.V.number_field_p_adic_transfer
