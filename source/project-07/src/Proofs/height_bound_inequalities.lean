module
public import Proofs.height_valuation_lift_bounds
public import Proofs.schwarz_lemma_heights
import Proofs.bounded_rational_expression
import Proofs.height_bound_constant
import Proofs.iteration_height_bounds

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.heights_valuations_kahler
open NumberField Module Polynomial IntermediateField bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding diophantine_approximation_height_bounds valuation_height_bounds_4.matrix_filtration_data Finset
  valuation_height_bounds_4.heights_valuations_kahler.iteration_height_bounds

private theorem auxiliary_inequality_pair {T₀ T a height_bound_exponent_core_height_inequality C Hc ℓ κ H₀ H E option_bool_fin_pair_type channel_compatible ceil_t_pow : ℝ}
    (hT₀ : 1 ≤ T₀) (h_indep_family : T₀ ≤ T) (ha : a ≤ T₀) (h_height_nonneg : 0 ≤ height_bound_exponent_core_height_inequality) (combined_geometry_hyp : height_bound_exponent_core_height_inequality ≤ T₀) (valuation_compat_3 : 0 ≤ C)
    (hC : C ≤ 2 * T₀ ^ 2) (h_hc_nonneg : 0 ≤ Hc) (h_continuous_on : Hc ≤ 4 * T₀ ^ 2 * (1 + H)) (nonneg_l : 0 ≤ ℓ) (hℓ : ℓ ≤ T)
    (hκ : κ ≤ 8 * T₀ ^ 4) (h_mem_ideal : 0 ≤ H₀) (hH : 0 ≤ H) (hE : 0 ≤ E) (hk : 1 ≤ ceil_t_pow)
    (h_indicator_sum : 1000 * T₀ ^ 10 ≤ option_bool_fin_pair_type) (cardinality_bound_3 : 1000 * T ^ 10 ≤ channel_compatible) :
    a * (1 + H₀ + (E + height_bound_exponent_core_height_inequality * (C * Hc / ceil_t_pow + 2 * ℓ))) ≤ option_bool_fin_pair_type * (1 + H₀ + E + H / ceil_t_pow) + channel_compatible ∧
      κ * (E + (C * Hc / ceil_t_pow + 2 * ℓ)) ≤ option_bool_fin_pair_type * (E + H / ceil_t_pow) + channel_compatible := by
  have transition_matrix_existence : 0 < ceil_t_pow := by linarith
  have hh' : 0 ≤ H / ceil_t_pow := div_nonneg hH transition_matrix_existence.le
  have h_bound_ratio : 1 / ceil_t_pow ≤ 1 := by rw [div_le_one transition_matrix_existence]; exact hk
  have ceil_nonneg_x : 0 ≤ 1 / ceil_t_pow := by positivity
  have valuation_subring_integral_2 : 0 ≤ T₀ := by linarith
  have h_charpoly_eval : C * Hc ≤ 8 * T₀ ^ 4 * (1 + H) := by
    calc C * Hc ≤ (2 * T₀ ^ 2) * (4 * T₀ ^ 2 * (1 + H)) := mul_le_mul hC h_continuous_on h_hc_nonneg (by positivity)
      _ = 8 * T₀ ^ 4 * (1 + H) := by ring
  have h_log_height_nonneg_2 : 0 ≤ C * Hc / ceil_t_pow := by positivity
  have hX : C * Hc / ceil_t_pow ≤ 8 * T₀ ^ 4 * (1 + H / ceil_t_pow) := by
    calc C * Hc / ceil_t_pow ≤ 8 * T₀ ^ 4 * (1 + H) / ceil_t_pow := div_le_div_of_nonneg_right h_charpoly_eval transition_matrix_existence.le
      _ = 8 * T₀ ^ 4 * (1 / ceil_t_pow + H / ceil_t_pow) := by ring
      _ ≤ 8 * T₀ ^ 4 * (1 + H / ceil_t_pow) := by gcongr
  have cumulative_implication : T₀ ^ 4 ≤ T₀ ^ 10 := pow_le_pow_right₀ hT₀ (by norm_num)
  have valuation_power_ratio_2 : T₀ ^ 6 ≤ T₀ ^ 10 := pow_le_pow_right₀ hT₀ (by norm_num)
  have cast_expansion_eq : T₀ ^ 8 ≤ T₀ ^ 10 := pow_le_pow_right₀ hT₀ (by norm_num)
  have analytic_approx : T₀ ≤ T₀ ^ 10 := by simpa using pow_le_pow_right₀ hT₀ (show 1 ≤ 10 by norm_num)
  have h_one_le_t : 1 ≤ T := hT₀.trans h_indep_family
  have h_cd_positive : T ^ 5 ≤ T ^ 10 := pow_le_pow_right₀ h_one_le_t (by norm_num)
  have t0_pow_bound : T₀ ^ 4 * T ≤ T ^ 5 := by
    calc T₀ ^ 4 * T ≤ T ^ 4 * T := by gcongr
      _ = T ^ 5 := by ring
  have power_bound_t : T₀ ^ 2 * T ≤ T ^ 5 := by
    calc T₀ ^ 2 * T ≤ T ^ 2 * T := by gcongr
      _ = T ^ 3 := by ring
      _ ≤ T ^ 5 := pow_le_pow_right₀ h_one_le_t (by norm_num)
  have t_plus_s1_ne : 0 ≤ T ^ 10 := by positivity
  constructor
  · have hQ : 0 ≤ 1 + H₀ + E + H / ceil_t_pow := by positivity
    have hinner : 1 + H₀ + (E + height_bound_exponent_core_height_inequality * (C * Hc / ceil_t_pow + 2 * ℓ)) ≤
        (1 + H₀ + E) + T₀ * (8 * T₀ ^ 4 * (1      + H / ceil_t_pow)) + 2 * T₀ * T := by
      have : height_bound_exponent_core_height_inequality * (C * Hc / ceil_t_pow + 2 * ℓ) ≤ T₀ * (8 * T₀ ^ 4 * (1 + H / ceil_t_pow) + 2 * T) :=
        mul_le_mul combined_geometry_hyp (by linarith) (by positivity) valuation_subring_integral_2
      linarith
    have h_analytic_closure : 0 ≤ 1 + H₀ + (E + height_bound_exponent_core_height_inequality * (C * Hc / ceil_t_pow + 2 * ℓ)) := by positivity
    calc a * (1 + H₀ + (E + height_bound_exponent_core_height_inequality * (C * Hc / ceil_t_pow + 2 * ℓ)))
        ≤ T₀ * ((1 + H₀ + E) + T₀ * (8 * T₀ ^     4 * (1 + H / ceil_t_pow)) + 2 * T₀ * T) :=
          mul_le_mul ha hinner h_analytic_closure valuation_subring_integral_2
      _ = T₀ * (1 + H₀ + E) + 8 * T₀ ^ 6 * (1     + H / ceil_t_pow) + 2 * (T₀ ^ 2 * T) := by ring
      _ ≤ 9 * T₀ ^ 10 * (1 + H₀ + E + H / ceil_t_pow) + 2 * T ^ 5 := by
          have e1 : T₀ * (1 + H₀ + E) ≤ T₀ ^      10 * (1 + H₀ + E + H / ceil_t_pow) :=
            mul_le_mul analytic_approx (by linarith) (by  positivity) (by positivity)
          have e2 : 8 * T₀ ^ 6 * (1 + H / ceil_t_pow) ≤ 8 * T₀ ^ 10 * (1 + H₀ + E + H / ceil_t_pow) := by
            have : 1 + H / ceil_t_pow ≤ 1 + H₀ + E + H / ceil_t_pow := by linarith
            have := mul_le_mul valuation_power_ratio_2 this (by positivity) (by positivity)
            linarith
          linarith
      _ ≤ option_bool_fin_pair_type * (1 + H₀ + E + H / ceil_t_pow) + channel_compatible := by
          have : 9 * T₀ ^ 10 ≤ option_bool_fin_pair_type := by linarith [pow_nonneg valuation_subring_integral_2 10]
          have := mul_le_mul_of_nonneg_right      this hQ
          linarith
  · have hinner : E + (C * Hc / ceil_t_pow + 2 * ℓ) ≤ E + 8 * T₀ ^ 4 * (1 + H / ceil_t_pow) + 2 * T := by linarith
    have h_analytic_closure : 0 ≤ E + (C * Hc / ceil_t_pow + 2 * ℓ) := by positivity
    calc κ * (E + (C * Hc / ceil_t_pow + 2 * ℓ)) ≤ 8 * T₀ ^ 4 * (E + 8 * T₀ ^ 4 * (1 + H / ceil_t_pow) + 2 * T) :=
          mul_le_mul hκ hinner h_analytic_closure (by positivity)
      _ = 8 * T₀ ^ 4 * E + 64 * T₀ ^ 8 * (H / ceil_t_pow) + (64 * T₀ ^ 8 + 16 * (T₀ ^ 4 * T)) := by     ring
      _ ≤ option_bool_fin_pair_type * (E + H / ceil_t_pow) + channel_compatible := by
          have e1 : 8 * T₀ ^ 4 * E ≤ option_bool_fin_pair_type * E := by
            apply mul_le_mul_of_nonneg_right _ hE; linarith [pow_nonneg valuation_subring_integral_2 10]
          have e2 : 64 * T₀ ^ 8 * (H / ceil_t_pow) ≤ option_bool_fin_pair_type * (H / ceil_t_pow) := by
            apply mul_le_mul_of_nonneg_right _ hh'; linarith [pow_nonneg valuation_subring_integral_2 10]
          have eval_rename_sum_inr_eq_aeval_map : 64 * T₀ ^ 8 + 16 * (T₀ ^ 4 * T) ≤ channel_compatible := by
            have : T₀ ^ 8 ≤ T ^ 10 := cast_expansion_eq.trans (pow_le_pow_left₀ valuation_subring_integral_2 h_indep_family 10)
            linarith
          linarith

private theorem height_bound_constant_upper_estimate (height_bound_exponent_core_height_inequality I : ℕ) : height_bound_constant_heights_valuations_kahler height_bound_exponent_core_height_inequality I ≤ 10 ^ 6 * (1 + I * 2 ^ I) * (height_bound_exponent_core_height_inequality + 1) ^ 2 := by
  unfold height_bound_constant_heights_valuations_kahler
  have h1 : (0 : ℝ) ≤ 1 + I * 2 ^ I := by positivity
  have h2 : (1 : ℝ) ≤ height_bound_exponent_core_height_inequality + 1 := by linarith [(Nat.cast_nonneg height_bound_exponent_core_height_inequality : (0 : ℝ) ≤ height_bound_exponent_core_height_inequality)]
  have h3 : (height_bound_exponent_core_height_inequality + 1 : ℝ) ≤ (height_bound_exponent_core_height_inequality + 1) ^ 2 := by nlinarith
  calc (100 : ℝ) * (1 + I * 2 ^ I) * (height_bound_exponent_core_height_inequality + 1) ≤ 10 ^ 6 * (1 + I * 2 ^ I) * (height_bound_exponent_core_height_inequality + 1) := by gcongr; norm_num
    _ ≤ 10 ^ 6 * (1 + I * 2 ^ I) * (height_bound_exponent_core_height_inequality + 1) ^ 2 := by gcongr

private theorem height_nonneg_heights_valuations_kahler_9 {F : Type} [Field F] [NumberField F] (x : F) : 0 ≤ ht x :=
  div_nonneg (Height.zero_le_logHeight₁ x) (by positivity)

private theorem sum_of_coefficient_heights_nonneg {F : Type} [Field F] [NumberField F] (G : F[X][X]) : 0 ≤ max_coeff_nat_abs G :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => height_nonneg_heights_valuations_kahler_9 _

set_option maxHeartbeats 4000000 in
theorem final_conclusion_lift_implies_property_heights_valuations_kahler_3 : final_conclusion_lift_implies_property_heights_valuations_kahler_2 := by
  intro hpf h_log_factorial_bound h_ratio_in_oval eventually_near_zero_2 h_last_arg h_intro_49 h_zero_set_cond h_intro_arg hgauge h_gauge_prop intro_last h_gauge_hypothesis
    hbl v_eval_ratio_eq hpe hee main_result_with_hypotheses_padic_matrix_lie_algebra bilinear_form_sub_left hgd coeff_eval_eq hgs alg_elem_in_bot_over_alg_closed h_poly_l1_norm G G' left_kernel_of_one_minus_eps hrep hcov bounded_integer_matrix_span hfh term_odcbdh slope_eq_lambda
  classical
  have h_inj_result : Lift G G^[99] := ⟨left_kernel_of_one_minus_eps.1, fun _ => le_rfl⟩
  have h_condition := h_gauge_prop hbl h_poly_l1_norm v_eval_ratio_eq hgd coeff_eval_eq G G^[99] h_inj_result hrep
  have h_main_result_5 := intro_last hgauge h_log_factorial_bound hbl hpe hee main_result_with_hypotheses_padic_matrix_lie_algebra bilinear_form_sub_left hgd hgs alg_elem_in_bot_over_alg_closed G G^[99] h_inj_result hrep hcov bounded_integer_matrix_span hfh term_odcbdh slope_eq_lambda
  have ideal_restriction_norm_bound := h_gauge_hypothesis hbl v_eval_ratio_eq bilinear_form_sub_left G G^[99] h_inj_result hrep hcov
  intro F K _ _ _ _ 𝓑 P₀ y g k H₀ H q M _ _ P j o a₀ a₁ log_height_upper_bound_height_bounds_and_monotonicity h_height_def_2 hq prime_avoid_divisibility hM ho ha
  have hI2 : 2 ≤ Fintype.card 𝓑.witt_polynomial_data_index_type := Fintype.one_lt_card_iff.2 ⟨a₀, a₁, ha⟩
  have hgen : 2 ≤ kaehler_differential_rank F K := by rw [(bilinear_form_sub_left F K 𝓑).2.2.2.1 log_height_upper_bound_height_bounds_and_monotonicity.smooth]; exact hI2
  have hg2 : 2 ≤ g := hI2.trans log_height_upper_bound_height_bounds_and_monotonicity.card_le
  have h_mem_ideal : 0 ≤ H₀ := (sum_of_coefficient_heights_nonneg P₀).trans log_height_upper_bound_height_bounds_and_monotonicity.height_le
  have hH : 0 ≤ H := h_mem_ideal.trans h_height_def_2
  have h_g_dominates : g ≤ G^[99] g := ((hbl G left_kernel_of_one_minus_eps.1).2.2.2.1 0 99 g g (by norm_num) le_rfl)
  obtain ⟨n₁, Φ₁, h_finset_bound, B₁, hn₁, hΦ₁, h_nonzero_bounded, hB₁, h_sequence_prop⟩ :=
    h_condition F K 𝓑 P₀ y g H₀ H q M P j o a₀ a₁ log_height_upper_bound_height_bounds_and_monotonicity h_height_def_2 hq prime_avoid_divisibility hM ho ha
  obtain ⟨n₂, Φ₂, Λ, set_2, Sc, h_choice_fn, h, r, N, B₂, hn₂, hΦ₂, h_mapped_matrix, hΛ, h_bounded_rational_expr, h_card_bound_19, h_height_bound_8, h_l_property, hh,
    hr, valuation_bound_submodule_2, hN, hB₂, hch⟩ := h_main_result_5 F K 𝓑 P₀ y g k H₀ H q M P j log_height_upper_bound_height_bounds_and_monotonicity h_height_def_2 hq prime_avoid_divisibility ⟨a₀⟩ hM
  obtain ⟨finite_subset_k0, S₀, B₃, h_card_bound_32, h_all_in_k0_2, h_regulator_bound, h_b3_exists, hlo⟩ := ideal_restriction_norm_bound F K 𝓑 P₀ y g H₀ log_height_upper_bound_height_bounds_and_monotonicity hgen
  obtain ⟨finset_k, vector_weight_support, card_sum_bound, h_nonempty, h_span_eq_germ_submodule, h_s_c_ne_zero⟩ := hcov F K 𝓑 P₀ y g H₀ log_height_upper_bound_height_bounds_and_monotonicity
  have encard_bound_and_vanishing : ∀ f ∈ Λ, ∃ algebraic_dependence_decomposition : Set (upper_range_set F K), algebraic_dependence_decomposition.encard ≤ G (G^[99] g) ∧ ∀ O ∉ algebraic_dependence_decomposition,
      ht (valuation_apply_x O f) ≤ G (G^[99] g) * (1 + G^[99] g * (1 + H) + ht (valuation_apply_x O 𝓑.t) + ht (valuation_apply_x O y)) :=
    fun f hf => (growth_iteration hrep log_height_upper_bound_height_bounds_and_monotonicity h_g_dominates (by
      have h1 : (1 : ℝ) ≤ (G^[99] g : ℝ) := by exact_mod_cast (show 1 ≤ G^[99] g by omega)
      nlinarith) (hΛ f hf).2).2
  choose! h_encard_bound_2 h_encard_bound_4 chosen_witness using encard_bound_and_vanishing
  set orthogonal_pair_2 : Finset K := insert 𝓑.t finset_k with h_witness_7
  set ker_cod_restrict : Finset K := (finite_subset_k0 ∪ orthogonal_pair_2) ∪ (finite_subset_k0 ∪ orthogonal_pair_2).image 𝓑.D with injectivity_proof
  set Ψ : Finset K := (Finset.univ.image 𝓑.s ∪ Finset.univ.image fun a => 𝓑.D (𝓑.s a)) ∪ ker_cod_restrict with hΨ
  set Φ : Fin (n₁ + n₂ + Ψ.card) → K :=
    Fin.append (Fin.append Φ₁ Φ₂) fun i => (Ψ.equivFin.symm i : K) with hΦ
  have prop_2 : ∀ f, Φ (Fin.castAdd Ψ.card (Fin.castAdd n₂ f)) = Φ₁ f := fun f => by simp [hΦ]
  have field_element_property : ∀ f, Φ (Fin.castAdd Ψ.card (Fin.natAdd n₁ f)) = Φ₂ f := fun f => by simp [hΦ]
  have equiv_fin_prop : ∀ f (hf : f ∈ Ψ), Φ (Fin.natAdd (n₁ + n₂) (Ψ.equivFin ⟨f, hf⟩)) = f := fun f hf => by simp [hΦ]
  have pd_nonzero : ∀ i, ∀ u ∈ h_choice_fn i, u ∈ P.sub_2 (insert (.inr i) (Set.range Sum.inl)) ∧ P.pd (.inr i) u ≠ 0 :=
    fun i u hu => ⟨IntermediateField.adjoin.mono _ _ _ (Set.biUnion_subset_biUnion_left (by simp))
      (h_l_property i u hu).2.2, (h_bounded_rational_expr _ (h_l_property i u hu).2.1).1⟩
  have h_basis_nonzero : ∀ u ∈ orthogonal_pair_2, 𝓑.D u ≠ 0 := fun u hu => by
    rcases Finset.mem_insert.1 hu with rfl | hu
    · rw [𝓑.det_t_eq_one]; exact one_ne_zero
    · exact (h_nonempty u hu).1
  obtain ⟨Ξ, h_dense_subspace, hT, hT', hsub, hdiff, log_height_rational_bound, prime_eq_p⟩ := h_intro_arg coeff_eval_eq F K log_height_upper_bound_height_bounds_and_monotonicity.to_multilinear_map 𝓑 log_height_upper_bound_height_bounds_and_monotonicity.smooth M P j o a₀ a₁ ho
    ha h_choice_fn finite_subset_k0 orthogonal_pair_2 pd_nonzero (fun u hu => (h_all_in_k0_2 u hu).1) h_basis_nonzero
  set dt : P.L := (Matrix.of fun b c => one_point_coords P (.inr (j c)) b).det with hdt
  set U : Finset P.L :=
    ((Finset.univ ×ˢ ker_cod_restrict).image fun p : M × K => P.x (.inr p.1) p.2) ∪
    ((Finset.univ.filter fun p : M × M => p.1 ≠ p.2).image fun p =>
      P.x (.inr p.1) 𝓑.t - P.x (.inr p.2) 𝓑.t) ∪ {1, dt} ∪
    ((Finset.univ.filter fun i => i ∉ insert o (Set.range j)).image fun i => ratio_def P j o a₀ a₁ i) ∪
    ((Finset.univ.filter fun i => i ∉ insert o (Set.range j)).image fun i =>
      P.pd (.inr i) (ratio_def P j o a₀ a₁ i)) ∪
    ((Finset.univ.filter fun i => i ∉ insert o (Set.range j)).image fun i => ratio_mod_p P j o a₀ a₁ i) ∪
    ((Finset.univ ×ˢ Finset.univ.filter fun i => i ∉ Set.range j).image fun p : 𝓑.witt_polynomial_data_index_type × M =>
      matrix_vector_product_heights_valuations_kahler P j p.1 p.2) with hU
  set 𝒰 : Finset P.L := h_finset_bound ∪ set_2 ∪ U with h𝒰
  set S : Finset F := Sc ∪ vector_weight_support ∪ S₀ ∪ {(N : F)} with hS
  set B : Set (upper_range_set F K) := B₁ ∪ B₂ ∪ B₃ ∪ ⋃ f ∈ Λ, h_encard_bound_2 f with hB
  have h_val_bound_6 : ∀ i, ∀ f ∈ ker_cod_restrict, P.x (.inr i) f ∈ U := fun i f hf => by
    rw [hU]; simp only [Finset.mem_union]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Finset.mem_image.2
      ⟨(i, f), Finset.mem_product.2 ⟨Finset.mem_univ _, hf⟩, rfl⟩))))))
  have h_dep_2 : ∀ i l, i ≠ l → P.x (.inr i) 𝓑.t - P.x (.inr l) 𝓑.t ∈ U := fun i l zero_set_degree_bound_degree_bounds_and_linear_dependence => by
    rw [hU]; simp only [Finset.mem_union]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Finset.mem_image.2
      ⟨(i, l), Finset.mem_filter.2 ⟨Finset.mem_univ _, zero_set_degree_bound_degree_bounds_and_linear_dependence⟩, rfl⟩))))))
  have extension_defect : (1 : P.L) ∈ U := by
    rw [hU]; simp only [Finset.mem_union]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (by simp)))))
  have h_subset_closure : ∀ i ∉ insert o (Set.range j), ratio_def P j o a₀ a₁ i ∈ U ∧ P.pd (.inr i) (ratio_def P j o a₀ a₁ i) ∈ U :=
    fun i hi => by
    rw [hU]; simp only [Finset.mem_union]
    exact ⟨Or.inl (Or.inl (Or.inl (Or.inr (Finset.mem_image.2
      ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩, rfl⟩)))), Or.inl (Or.inl (Or.inr (Finset.mem_image.2
      ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩, rfl⟩)))⟩
  have h_mem_union_2 : ∀ u ∈ U, u ∈ 𝒰 := fun u hu => by rw [h𝒰]; exact Finset.mem_union_right _ hu
  have h_mem_univ : ∀ u ∈ set_2, u ∈ 𝒰 := fun u hu => by
    rw [h𝒰]; exact Finset.mem_union_left _ (Finset.mem_union_right _ hu)
  have h_pert_in : ∀ i, ∀ u, u ∈ Ξ i ∨ u ∈ h_dense_subspace i → u ∈ 𝒰 ∧ P.pd (.inr i) u ∈ 𝒰 := by
    intro i u hu
    rcases prime_eq_p i u (Finset.mem_union.2 hu) with hc | ⟨f, hf, rfl⟩ | ⟨l, hl, rfl⟩ | ⟨hi, rfl⟩
    · exact ⟨h_mem_univ _ (h_l_property i u hc).1, h_mem_univ _ (h_l_property i u hc).2.1⟩
    · refine ⟨h_mem_union_2 _ (h_val_bound_6 i f (Finset.mem_union_left _ hf)), ?_⟩
      have hpd : P.pd (.inr i) (P.x (.inr i) f) = P.x (.inr i) (𝓑.D f) := by simp [P.pd_diagonal]
      rw [hpd]
      exact h_mem_union_2 _ (h_val_bound_6 i _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hf)))
    · refine ⟨h_mem_union_2 _ (h_dep_2 i l (Ne.symm hl)), ?_⟩
      have hpd : P.pd (.inr i) (P.x (.inr i) 𝓑.t - P.x (.inr l) 𝓑.t) = 1 := by
        simp [P.pd_diagonal, Ne.symm hl, 𝓑.det_t_eq_one]
      rw [hpd]
      exact h_mem_union_2 _ extension_defect
    · exact ⟨h_mem_union_2 _ (h_subset_closure i hi).1, h_mem_union_2 _ (h_subset_closure i hi).2⟩
  have h_log_house_bound_4 := iteration_height_bounds.main_iteration_step_iteration_height_bounds hbl h_poly_l1_norm coeff_eval_eq left_kernel_of_one_minus_eps hrep P j o a₀ a₁ log_height_upper_bound_height_bounds_and_monotonicity h_height_def_2 hM ho ha hg2 h_mem_ideal hH h_g_dominates
    hn₁ hΦ₁ h_nonzero_bounded hB₁ hn₂ hΦ₂ h_mapped_matrix h_bounded_rational_expr h_card_bound_19 h_height_bound_8 valuation_bound_submodule_2 hN hB₂ h_card_bound_32 h_all_in_k0_2 h_regulator_bound h_b3_exists card_sum_bound h_nonempty h_span_eq_germ_submodule h_encard_bound_4 hT hT' hdiff ker_cod_restrict Ψ injectivity_proof hΨ
    Φ prop_2 field_element_property equiv_fin_prop (fun f => by simp [hΦ]) U 𝒰 S B hU h𝒰 hS hB
  refine ⟨n₁ + n₂ + Ψ.card, Φ, 𝒰, S, Ξ, h_dense_subspace, B, h_log_house_bound_4.1, h_log_house_bound_4.2.1, h_log_house_bound_4.2.2.1, h_log_house_bound_4.2.2.2.1, hT, hT',
    h_pert_in, h_log_house_bound_4.2.2.2.2, ?_⟩
  intro x z E hE hx homogeneous_form_eval_diophantine_approximation_main_2 hz hsF hsB
  have hxB : ∀ i, x i ∉ B₁ ∧ x i ∉ B₂ ∧ x i ∉ B₃ ∧ ∀ f ∈ Λ, x i ∉ h_encard_bound_2 f := fun i => by
    have h1 := (hx i).1
    rw [hB] at h1
    simp only [Set.mem_union, Set.mem_iUnion, not_or, not_exists] at h1
    exact ⟨h1.1.1.1, h1.1.1.2, h1.1.2, fun f hf => h1.2 f hf⟩
  have h_diff_at : ∀ i f, Φ f ∈ (x i).1 := fun i f => (hx i).2.2 f
  have h_frobenius_lift : ∀ i, ∀ f ∈ Ψ, f ∈ (x i).1 := fun i f hf => by rw [← equiv_fin_prop f hf]; exact h_diff_at i _
  have hmem : ∀ i, ∀ f ∈ (x i).1, P.x (.inr i) f ∈ z.A ∧ z.val (P.x (.inr i) f) = valuation_apply_x (x i) f :=
    fun i f hf => homogeneous_form_eval_diophantine_approximation_main_2.mem (.inr i) f hf
  have h_z_in_analytic : ∀ u, z.val u ≠ 0 → u ∈ z.A := fun u hu => by
    by_contra hn; exact hu (bounded_height_framework.valuation_transcendence_main.derivation_height_bounds_2.valuation_ring_finite_places.val_of_not_mem_eq_zero z hn)
  have h_bound_29 : ∀ u ∈ U, z.val u ≠ 0 := fun u hu => hz u (h_mem_union_2 u hu)
  have h_f_in_psi : ∀ f ∈ ker_cod_restrict, f ∈ Ψ := fun f hf => Finset.mem_union_right _ hf
  have b_set_in_psi : ∀ a, 𝓑.s a ∈ Ψ := fun a =>
    Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ a)))
  have h_d_mem_psi : ∀ a, 𝓑.D (𝓑.s a) ∈ Ψ := fun a =>
    Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.2 ⟨a, Finset.mem_univ a, rfl⟩))
  have h_set_closed : ∀ u ∈ orthogonal_pair_2, u ∈ ker_cod_restrict ∧ 𝓑.D u ∈ ker_cod_restrict := fun u hu =>
    ⟨Finset.mem_union_left _ (Finset.mem_union_right _ hu),
      Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_union_right _ hu))⟩
  have closure_under_d : ∀ u ∈ finite_subset_k0, u ∈ ker_cod_restrict ∧ 𝓑.D u ∈ ker_cod_restrict := fun u hu =>
    ⟨Finset.mem_union_left _ (Finset.mem_union_left _ hu),
      Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_union_left _ hu))⟩
  have ev : ∀ i, ∀ f ∈ Ψ, valuation_apply_x (x i) f = z.val (P.x (.inr i) f) := fun i f hf =>
    (hmem i f (h_frobenius_lift i f hf)).2.symm
  obtain ⟨det_bound_divisibility, h_bound_70, det_bound_remainder⟩ := h_sequence_prop x z
    (fun i => ⟨(hxB i).1, (hx i).2.1, fun f => by rw [← prop_2]; exact h_diff_at i _⟩) homogeneous_form_eval_diophantine_approximation_main_2
    (fun u hu => hz u (by rw [h𝒰]; exact Finset.mem_union_left _ (Finset.mem_union_left _ hu)))
  obtain ⟨c, m, e, coeff_nonzero_bound, h_aeval_ne_zero_4⟩ := hch x z
    (fun i => ⟨(hxB i).2.1, (hx i).2.1, fun f => by rw [← field_element_property]; exact h_diff_at i _⟩) homogeneous_form_eval_diophantine_approximation_main_2
    (fun u hu => hz u (h_mem_univ u hu))
  set s_prime : Finset F := (Finset.univ ×ˢ Λ).image (fun p : M × K => valuation_apply_x (x p.1) p.2) with h_tensor_set
  set Hc : ℝ := G^[99] g * (1 + H) + G (G^[99] g) * (1 + G^[99] g * (1 + H) + 2 * H) with h_continuous_on
  have wronskian_valuation_bounds_2 : (1 : ℝ) ≤ G^[99] g := by exact_mod_cast (show 1 ≤ G^[99] g by omega)
  have iterate_nonneg : (0 : ℝ) ≤ G (G^[99] g) := Nat.cast_nonneg _
  have h_hc_nonneg : 0 ≤ Hc := by rw [h_continuous_on]; positivity
  have ht_le_hc : ∀ s ∈ Sc ∪ s_prime, ht s ≤ Hc := by
    intro s hs
    rcases Finset.mem_union.1 hs with hs | hs
    · have h1 := (h_height_bound_8 s hs).2
      have h2 : 0 ≤ (G (G^[99] g) : ℝ) * (1 + G^[99] g * (1 + H) + 2 * H) := by positivity
      rw [h_continuous_on]; linarith
    · obtain ⟨⟨i, f⟩, hp, rfl⟩ := Finset.mem_image.1 hs
      have hf : f ∈ Λ := (Finset.mem_product.1 hp).2
      have h1 := chosen_witness f hf (x i) ((hxB i).2.2.2 f hf)
      have height_eq_one_when_in_ring := ((hx i).2.1.2.2 𝓑.t (Or.inl rfl)).2
      have height_of_pair_u_one := ((hx i).2.1.2.2 y (Or.inr (Or.inl rfl))).2
      have h3 : (G (G^[99] g) : ℝ) * (1 + G^[99] g * (1 + H) + ht (valuation_apply_x (x i) 𝓑.t) + ht (valuation_apply_x (x i) y)) ≤
          G (G^[99] g) * (1 + G^[99] g * (1 + H) + 2 * H) := by
        apply mul_le_mul_of_nonneg_left _ iterate_nonneg; linarith
      have h4 : 0 ≤ (G^[99] g : ℝ) * (1 + H) := by positivity
      rw [h_continuous_on]; linarith
  have hcov' : ∀ i (w : FinitePlace F), (∀ s ∈ S, w s = 1) → ∃ u ∈ orthogonal_pair_2, w (z.val (P.x (.inr i) u)) = 1 ∧
      ∀ a b, w (z.val (one_point_coords P (.inr i) a)) ≤ w (z.val (P.x (.inr i) (𝓑.D u))) ∧
        w (z.val (one_point_coords P (.inr i) a) * z.val (P.x (.inr i) (𝓑.D (𝓑.s b))) -
          z.val (P.x (.inr i) (𝓑.D (𝓑.s a))) * z.val (one_point_coords P (.inr i) b)) ≤
            w (z.val (P.x (.inr i) (𝓑.D u))) ^ 3 := by
    intro i w hw
    have complex_sign_to_zmod2 : ∀ u ∈ finset_k, valuation_apply_x (x i) u ≠ 0 := fun u hu => by
      have hu1 := (h_set_closed u (Finset.mem_insert_of_mem hu)).1
      rw [ev i u (h_f_in_psi u hu1)]; exact h_bound_29 _ (h_val_bound_6 i u hu1)
    have h_norm_convergence : IsNonarchimedean (w.1 : AbsoluteValue F ℝ) := fun a b => FinitePlace.add_le w a b
    obtain ⟨u, hu, hu1, hab⟩ := ((h_s_c_ne_zero (x i) H (hx i).2.1 complex_sign_to_zmod2) w.1).2 h_norm_convergence
      (fun c hc => (hw c (by rw [hS]; simp [hc])).le)
    have hu' := h_set_closed u (Finset.mem_insert_of_mem hu)
    refine ⟨u, Finset.mem_insert_of_mem hu, ?_, fun a b => ⟨?_, ?_⟩⟩
    · rw [← ev i u (h_f_in_psi u hu'.1)]; exact hu1
    · have h1 := (hab a b).1
      rw [ev i _ (b_set_in_psi a), ev i _ (h_f_in_psi _ hu'.2)] at h1
      exact h1
    · have h1 := (hab a b).2
      have m1 := (hmem i _ (h_frobenius_lift i _ (b_set_in_psi a))).1
      have double_poly_map := (hmem i _ (h_frobenius_lift i _ (h_d_mem_psi b))).1
      have implication_chain_3 := (hmem i _ (h_frobenius_lift i _ (b_set_in_psi b))).1
      have galois_division_valuation := (hmem i _ (h_frobenius_lift i _ (h_d_mem_psi a))).1
      have h_int_structure : 𝓑.s a * 𝓑.D (𝓑.s b) - 𝓑.s b * 𝓑.D (𝓑.s a) ∈ (x i).1 :=
        sub_mem (mul_mem (h_frobenius_lift i _ (b_set_in_psi a)) (h_frobenius_lift i _ (h_d_mem_psi b)))
          (mul_mem (h_frobenius_lift i _ (b_set_in_psi b)) (h_frobenius_lift i _ (h_d_mem_psi a)))
      have hW : valuation_apply_x (x i) (𝓑.s a * 𝓑.D (𝓑.s b) - 𝓑.s b * 𝓑.D (𝓑.s a)) =
          z.val (one_point_coords P (.inr i) a) * z.val (P.x (.inr i) (𝓑.D (𝓑.s b))) -
            z.val (P.x (.inr i) (𝓑.D (𝓑.s a))) * z.val (one_point_coords P (.inr i) b) := by
        rw [← (hmem i _ h_int_structure).2, map_sub, map_mul, map_mul,
          bounded_height_framework.valuation_transcendence_main.derivation_height_bounds_2.valuation_ring_finite_places.val_subtraction z (z.A.mul_mem m1 double_poly_map) (z.A.mul_mem implication_chain_3 galois_division_valuation),
          bounded_height_framework.valuation_transcendence_main.derivation_height_bounds_2.valuation_ring_finite_places.valuation_preserves_multiplication_valuation_ring_hom_and_derivations z m1 double_poly_map,
          bounded_height_framework.valuation_transcendence_main.derivation_height_bounds_2.valuation_ring_finite_places.valuation_preserves_multiplication_valuation_ring_hom_and_derivations z implication_chain_3 galois_division_valuation]
        unfold one_point_coords; ring
      rw [hW, ev i _ (h_f_in_psi _ hu'.2)] at h1
      exact h1
  have one_point_in_za : ∀ i a, one_point_coords P (.inr i) a ∈ z.A ∧ P.x (.inr i) (𝓑.D (𝓑.s a)) ∈ z.A := fun i a =>
    ⟨(hmem i _ (h_frobenius_lift i _ (b_set_in_psi a))).1, (hmem i _ (h_frobenius_lift i _ (h_d_mem_psi a))).1⟩
  have h_log_abs_norm_2 : dt ∈ U := by
    rw [hU]; simp only [Finset.mem_union]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (by simp)))))
  have h_dt_in_z : dt ∈ z.A := h_z_in_analytic _ (h_bound_29 _ h_log_abs_norm_2)
  have h_inv_in_set : dt⁻¹ ∈ z.A := homogeneous_form_eval_diophantine_approximation_main_2.inv _ h_dt_in_z (h_bound_29 _ h_log_abs_norm_2)
  have hadj : ∀ a b, (Matrix.of fun b c => one_point_coords P (.inr (j c)) b).adjugate a b ∈ z.A := by
    intro a b
    let A' : Matrix 𝓑.witt_polynomial_data_index_type 𝓑.witt_polynomial_data_index_type z.A := fun b c => ⟨one_point_coords P (.inr (j c)) b, (one_point_in_za (j c) b).1⟩
    have hA' : z.A.subtype.mapMatrix A' = Matrix.of fun b c => one_point_coords P (.inr (j c)) b := by ext; rfl
    rw [← hA', ← RingHom.map_adjugate]
    exact (A'.adjugate a b).2
  have hdc : ∀ a b, matrix_entry_inverse P j a b ∈ z.A := fun a b => by
    unfold matrix_entry_inverse
    rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv']
    exact z.A.mul_mem h_inv_in_set (hadj a b)
  have h_u_le_d : ∀ a, ∀ i ∉ Set.range j, matrix_vector_product_heights_valuations_kahler P j a i ∈ U := fun a i hi => by
    rw [hU]; simp only [Finset.mem_union]
    exact Or.inr (Finset.mem_image.2 ⟨(a, i), Finset.mem_product.2 ⟨Finset.mem_univ _,
      Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩⟩, rfl⟩)
  have hUS : ∀ i ∉ insert o (Set.range j), ratio_mod_p P j o a₀ a₁ i ∈ U := fun i hi => by
    rw [hU]; simp only [Finset.mem_union]
    exact Or.inl (Or.inr (Finset.mem_image.2 ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩, rfl⟩))
  have hS0 : ∀ s ∈ S, s ≠ 0 := by
    intro s hs; rw [hS] at hs
    simp only [Finset.mem_union, Finset.mem_singleton] at hs
    rcases hs with ((hs | hs) | hs) | rfl
    · exact (h_height_bound_8 s hs).1
    · exact (h_span_eq_germ_submodule s hs).1
    · exact (h_regulator_bound s hs).1
    · exact Nat.cast_ne_zero.2 (by omega)
  obtain ⟨h_extra_15, h_prod_bound⟩ := auxiliary_height_bound_main_heights_valuations_kahler hpf h_log_factorial_bound h_ratio_in_oval eventually_near_zero_2 h_last_arg h_intro_49 h_zero_set_cond P j o a₀ a₁ k ho z S Sc s_prime
    Ξ h_dense_subspace h_choice_fn orthogonal_pair_2 finite_subset_k0 c h m e r N E Hc homogeneous_form_eval_diophantine_approximation_main_2.const
    (fun i u hu => Finset.mem_inter.1 (hsub i (Finset.mem_union_left _ hu)))
    (fun i f hf => Finset.mem_inter.1 (hsub i (Finset.mem_union_right _
      (Finset.mem_map_of_mem _ (Finset.mem_union_right _ hf)))))
    (fun i f hf => (Finset.mem_inter.1 (hsub i (Finset.mem_union_right _
      (Finset.mem_map_of_mem _ (Finset.mem_union_left _ hf))))).1)
    hdiff log_height_rational_bound
    (fun i u hu => ⟨hz _ (h_pert_in i u (Finset.mem_union.1 hu)).1, hz _ (h_pert_in i u (Finset.mem_union.1 hu)).2⟩)
    one_point_in_za hdc (fun a i hi => h_bound_29 _ (h_u_le_d a i hi)) (fun i => hz _ (h_mem_univ _ (hh i)))
    (fun i hi => h_bound_29 _ (hUS i hi)) coeff_nonzero_bound hr valuation_bound_submodule_2 homogeneous_form_eval_diophantine_approximation_main_2.inv (by rw [hS]; simp)
    ⟨𝓑.t, Finset.mem_insert_self _ _⟩ (fun s hs => by rw [hS]; simp [hs]) ht_le_hc h_hc_nonneg hcov'
    (fun w μ hw hμ => ⟨fun ν hν hS' h_lambda_nonneg_3 dominates_image_bound => (h_aeval_ne_zero_4 w μ hw hμ).1 ν hν hS'
      (fun i f hf => h_lambda_nonneg_3 _ (Finset.mem_image.2 ⟨(i, f), Finset.mem_product.2 ⟨Finset.mem_univ _, hf⟩, rfl⟩)) dominates_image_bound,
      (h_aeval_ne_zero_4 w μ hw hμ).2⟩) hE hsF hsB
  obtain ⟨h_b_in_ideal, h_growth_bound_2, h_growth_bound_5, -, growth_bound, h2g, cardinality_bound_3, h_indicator_sum⟩ := iterate_growth_bounds_iteration_height_bounds hbl left_kernel_of_one_minus_eps g k
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast valuation_bound_submodule_2
  have nonneg_l : 0 ≤ Real.log N := Real.log_nonneg hN1
  have hℓ : Real.log N ≤ G^[110] (g + k) := by
    have h1 : Real.log N ≤ Real.log ((2 : ℝ) ^ G^[99] (g + k)) :=
      Real.log_le_log (by linarith) (by exact_mod_cast hN)
    rw [Real.log_pow] at h1
    have h2 : Real.log 2 < 1 := by have := Real.log_two_lt_d9; linarith
    have h3 : (G^[99] (g + k) : ℝ) ≤ G^[110] (g + k) := by exact_mod_cast h_b_in_ideal 99 (by norm_num) _ le_rfl
    have h4 : (0 : ℝ) ≤ G^[99] (g + k) := Nat.cast_nonneg _
    have h5 : (G^[99] (g + k) : ℝ) * Real.log 2 ≤ G^[99] (g + k) := mul_le_of_le_one_right h4 h2.le
    linarith
  have h_iterate_bound_10 : g ≤ G^[110] g := by simpa using h_growth_bound_2 0 (by norm_num) g le_rfl
  have h_iterate_lower_bound_4 : (1 : ℝ) ≤ G^[110] g := by exact_mod_cast (show 1 ≤ G^[110] g by omega)
  have h_cutoff_estimate : (g : ℝ) ≤ G^[110] g := by exact_mod_cast h_iterate_bound_10
  have pow_le_self_2 : (G^[110] g : ℝ) ≤ (G^[110] g : ℝ) ^ 2 := by nlinarith
  have h_g_iter_sq : (G^[110] g : ℝ) * G^[110] g = (G^[110] g : ℝ) ^ 2 := by ring
  have h_12 : (G^[99] g : ℝ) ≤ G^[110] g := by exact_mod_cast h_growth_bound_2 99 (by norm_num) g le_rfl
  have h_iterate_bound_32 : (G (G^[99] g) : ℝ) ≤ G^[110] g := by
    have : G (G^[99] g) = G^[100] g := (Function.iterate_succ_apply' G 99 g).symm
    rw [this]; exact_mod_cast h_growth_bound_2 100 (by norm_num) g le_rfl
  have hMg : (Fintype.card M : ℝ) ≤ g := by exact_mod_cast hM
  have h_i_max : (Fintype.card 𝓑.witt_polynomial_data_index_type : ℝ) ≤ g := by exact_mod_cast log_height_upper_bound_height_bounds_and_monotonicity.card_le
  have hC : ((Sc.card : ℝ) + s_prime.card) ≤ 2 * (G^[110] g : ℝ) ^ 2 := by
    have h1 : s_prime.card ≤ Fintype.card M * Λ.card := by
      refine Finset.card_image_le.trans ?_
      rw [Finset.card_product, Finset.card_univ]
    have h_coeff_eq_5 : (s_prime.card : ℝ) ≤ Fintype.card M * Λ.card := by exact_mod_cast h1
    have h2 : (Λ.card : ℝ) ≤ G^[99] g := by exact_mod_cast h_mapped_matrix
    have h3 : (Sc.card : ℝ) ≤ G^[99] g := by exact_mod_cast h_card_bound_19
    have h4 : (Fintype.card M : ℝ) * Λ.card ≤ G^[110] g * G^[110] g :=
      mul_le_mul (hMg.trans h_cutoff_estimate) (h2.trans h_12) (Nat.cast_nonneg _) (by linarith)
    linarith
  have h_c_property : Hc ≤ 4 * (G^[110] g : ℝ) ^ 2 * (1 + H) := by
    rw [h_continuous_on]
    have h1 : (G^[99] g : ℝ) * (1 + H) ≤ G^[110] g * (1 + H) := mul_le_mul_of_nonneg_right h_12 (by linarith)
    have h2 : (G (G^[99] g) : ℝ) * (1 + G^[99] g * (1 + H) + 2 * H) ≤
        G^[110] g * (1 + G^[110] g * (1 + H) + 2 * H) :=
      mul_le_mul h_iterate_bound_32 (by linarith) (by positivity) (by linarith)
    have e1 : (G^[110] g : ℝ) * (1 + H) ≤ (G^[110] g : ℝ) ^ 2 * (1 + H) :=
      mul_le_mul_of_nonneg_right pow_le_self_2 (by linarith)
    have e2 : (G^[110] g : ℝ) * (1 + G^[110] g * (1 + H) + 2 * H) =
        (G^[110] g : ℝ) ^ 2 * (1 + H) + G^[110] g * (1 + 2 * H) := by ring
    have eval_rename_sum_inr_eq_aeval_map : (G^[110] g : ℝ) * (1 + 2 * H) ≤ 2 * ((G^[110] g : ℝ) ^ 2 * (1 + H)) := by
      have : (G^[110] g : ℝ) * (1 + 2 * H) ≤ 2 * ((G^[110] g : ℝ) * (1 + H)) := by nlinarith
      linarith
    linarith
  have hκ : height_bound_constant_heights_valuations_kahler (Fintype.card M) (Fintype.card 𝓑.witt_polynomial_data_index_type) ≤ 8 * (G^[110] g : ℝ) ^ 4 := by
    refine (height_bound_constant_upper_estimate _ _).trans ?_
    have h_deriv_ge_two : (10 : ℝ) ^ 6 * 2 ^ g ≤ G^[110] g := by exact_mod_cast h2g
    have hI2 : (2 : ℝ) ^ Fintype.card 𝓑.witt_polynomial_data_index_type ≤ 2 ^ g := pow_le_pow_right₀ (by norm_num) log_height_upper_bound_height_bounds_and_monotonicity.card_le
    have hA : (10 : ℝ) ^ 6 * (1 + Fintype.card 𝓑.witt_polynomial_data_index_type * 2 ^ Fintype.card 𝓑.witt_polynomial_data_index_type) ≤ 2 * (G^[110] g) ^ 2 := by
      have h1 : (1 : ℝ) ≤ 2 ^ g := one_le_pow₀ (by norm_num)
      have h3 : (Fintype.card 𝓑.witt_polynomial_data_index_type : ℝ) * 2 ^ Fintype.card 𝓑.witt_polynomial_data_index_type ≤ g * 2 ^ g :=
        mul_le_mul h_i_max hI2 (by positivity) (Nat.cast_nonneg _)
      have h4 : (10 : ℝ) ^ 6 * (g * 2 ^ g) ≤ G^[110] g * G^[110] g := by
        have : (10 : ℝ) ^ 6 * (g * 2 ^ g) = g * (10 ^ 6 * 2 ^ g) := by ring
        rw [this]; exact mul_le_mul h_cutoff_estimate h_deriv_ge_two (by positivity) (by linarith)
      have h5 : (10 : ℝ) ^ 6 ≤ 10 ^ 6 * 2 ^ g := le_mul_of_one_le_right (by norm_num) h1
      have reduction_coordinate_height_dichotomy : (10 : ℝ) ^ 6 * (Fintype.card 𝓑.witt_polynomial_data_index_type * 2 ^ Fintype.card 𝓑.witt_polynomial_data_index_type) ≤ 10 ^ 6 * (g * 2 ^ g) :=
        mul_le_mul_of_nonneg_left h3 (by norm_num)
      have h7 : (10 : ℝ) ^ 6 * (1 + Fintype.card 𝓑.witt_polynomial_data_index_type * 2 ^ Fintype.card 𝓑.witt_polynomial_data_index_type) =
        10 ^ 6 + 10 ^ 6 * (Fintype.card 𝓑.witt_polynomial_data_index_type * 2 ^ Fintype.card 𝓑.witt_polynomial_data_index_type) := by ring
      linarith
    have hB : ((Fintype.card M : ℝ) + 1) ^ 2 ≤ 4 * (G^[110] g) ^ 2 := by
      have h1 : (Fintype.card M : ℝ) + 1 ≤ 2 * G^[110] g := by linarith
      have h2 := pow_le_pow_left₀ (by positivity) h1 2
      have h3 : (2 * (G^[110] g : ℝ)) ^ 2 = 4 * (G^[110] g) ^ 2 := by ring
      linarith
    calc (10 : ℝ) ^ 6 * (1 + Fintype.card 𝓑.witt_polynomial_data_index_type * 2 ^ Fintype.card 𝓑.witt_polynomial_data_index_type) * (Fintype.card M + 1) ^ 2
        ≤ (2 * (G^[110] g) ^ 2) * (4 * (G^[110] g) ^ 2) := mul_le_mul hA hB (by positivity) (by positivity)
      _ = 8 * (G^[110] g : ℝ) ^ 4 := by ring
  have from_membership : (1 : ℝ) ≤ k + 1 := by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  have h_iterate_bound_28 : 1000 * (G^[110] g : ℝ) ^ 10 ≤ G' g := by exact_mod_cast h_indicator_sum
  have h_iterate_bound_25 : 1000 * (G^[110] (g + k) : ℝ) ^ 10 ≤ G' (g + k) := by exact_mod_cast cardinality_bound_3
  have h_iterate_g_le_iterate_gk : (G^[110] g : ℝ) ≤ G^[110] (g + k) := by exact_mod_cast h_growth_bound_5
  have h_twenty_over_r_lt_a := fun κ (hκ' : κ ≤ 8 * (G^[110] g : ℝ) ^ 4) => auxiliary_inequality_pair (T₀ := G^[110] g)
    (T := G^[110] (g + k)) (a := G^[99] g) (height_bound_exponent_core_height_inequality := Fintype.card M) (C := Sc.card + s_prime.card) (Hc := Hc)
    (ℓ := Real.log N) (κ := κ) (H₀ := H₀) (H := H) (E := E) (option_bool_fin_pair_type := G' g) (channel_compatible := G' (g + k)) (ceil_t_pow := k + 1)
    h_iterate_lower_bound_4 h_iterate_g_le_iterate_gk h_12 (Nat.cast_nonneg _) (hMg.trans h_cutoff_estimate)
    (add_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) hC h_hc_nonneg h_c_property nonneg_l
    (by exact_mod_cast hℓ) hκ' h_mem_ideal hH hE from_membership h_iterate_bound_28 h_iterate_bound_25
  refine ⟨fun i => ?_, det_bound_divisibility, h_bound_70, fun i hi => ⟨(det_bound_remainder i hi).1, (det_bound_remainder i hi).2.1, fun a => ?_,
    fun i' hi' => ⟨(det_bound_remainder i hi).2.2 i' hi', ?_⟩⟩⟩
  · have hlo_instance := hlo P.L (P.pd (.inr i)) (P.x (.inr i)) z (x i)
      (S.map ⟨algebraMap F P.L, (algebraMap F P.L).injective⟩) _ (hxB i).2.2.1 (hmem i) homogeneous_form_eval_diophantine_approximation_main_2.const
      (fun f => bounded_height_framework.valuation_transcendence_main.derivation_height_bounds_2.pairing_determinant_cross_ratio.pd_x_same_index P i f) homogeneous_form_eval_diophantine_approximation_main_2.inv
      (fun u hu => ⟨h_frobenius_lift i u (h_f_in_psi u (closure_under_d u hu).1), h_frobenius_lift i _ (h_f_in_psi _ (closure_under_d u hu).2), by
        rw [ev i u (h_f_in_psi u (closure_under_d u hu).1)]; exact h_bound_29 _ (h_val_bound_6 i u (closure_under_d u hu).1)⟩)
      (fun s hs => Finset.mem_map_of_mem _ (by rw [hS]; exact Finset.mem_union_left _ (Finset.mem_union_right _ hs)))
      (add_nonneg hE (mul_nonneg (Nat.cast_nonneg _) (add_nonneg (div_nonneg (mul_nonneg
        (add_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) h_hc_nonneg) (by linarith)) (by linarith)))) (h_extra_15 i)
    have hy0 := height_nonneg_heights_valuations_kahler_9 (valuation_apply_x (x i) y)
    have := (h_twenty_over_r_lt_a _ hκ).1
    linarith
  · have h1 := (h_prod_bound i hi i hi).1 a
    have := (h_twenty_over_r_lt_a _ hκ).2
    linarith
  · have h1 := (h_prod_bound i hi i' hi').2
    have := (h_twenty_over_r_lt_a _ hκ).2
    linarith

end valuation_height_bounds_4.heights_valuations_kahler
